#!/usr/bin/env python3
"""Interior-defect weighted phase test for the m=3,a=0,b=1 row.

This exploratory/certifying checker extends the two-gap weighted model to
fifteen holes.  Unlike the conservative m=2 audit, it generates only the
strictly interior hidden-hole intervals that an actual two-gap component can
have.  A memoized threshold search computes the exact special-trail capacity
by special cost, ordinary reset count, and ordinary reset-hole weight.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import pathlib

from frontier_m2_r0_templates import TemplateModel


IDENTITY = tuple(range(6))
HERE = pathlib.Path(__file__).resolve().parent


class InteriorCapacitySearch:
    def __init__(self):
        self.model = TemplateModel()
        self.rows = {}
        self.identity = {}
        self.special_rows = {}
        self.special_identity = {}
        for alpha in range(120):
            for length in range(1, 6):
                self.rows[alpha, length] = []
            for cost in range(1, 4):
                self.special_rows[alpha, cost] = []
        for index, candidate in enumerate(self.model.candidates):
            alpha, beta = self.model.labels[index]
            length = len(candidate["states"])
            classes = tuple(candidate["covered"])
            full_mask = sum(1 << value for value in classes)
            block = 1 << candidate["block"]
            row = (index, beta, full_mask, block, length)
            self.rows[alpha, length].append(row)
            if candidate["states"][0] == IDENTITY:
                assert length not in self.identity
                self.identity[length] = row
            for omitted in range(1, length):
                cost = 5 - length + omitted
                if cost not in (1, 2, 3):
                    continue
                for start in range(1, length - omitted):
                    retained = classes[:start] + classes[start + omitted:]
                    assert len(retained) == 5 - cost
                    mask = sum(1 << value for value in retained)
                    special = (
                        index, beta, mask, block, length, start, omitted
                    )
                    self.special_rows[alpha, cost].append(special)
                    if candidate["states"][0] == IDENTITY:
                        self.special_identity.setdefault(cost, []).append(
                            special
                        )
        assert set(self.identity) == set(range(1, 6))
        assert set(self.special_identity) == {1, 2, 3}

    def exists(self, cost, reset_count, reset_holes, full_target,
               full_first=False):
        failed = set()
        nodes = 0
        witness = None

        def visit(beta, class_mask, block_mask, resets, holes, fulls,
                  full_run, segment_cap, special_used, path):
            nonlocal nodes, witness
            nodes += 1
            if (special_used and resets == reset_count
                    and holes == reset_holes and fulls >= full_target):
                witness = path
                return True
            remaining_resets = reset_count - resets
            remaining_holes = reset_holes - holes
            if (remaining_resets < 0
                    or remaining_holes < 2 * remaining_resets
                    or remaining_holes > 4 * remaining_resets):
                return False

            # Every remaining reset creates a following segment of at most
            # three full rows.  The special row, if unused, can create one
            # segment of at most four.  This is an upper bound regardless of
            # their future order.
            maximum_extra = segment_cap - full_run
            maximum_extra += 3 * remaining_resets
            if not special_used:
                maximum_extra += 4
            remaining_classes = 120 - bin(class_mask).count("1")
            reset_classes = 5 * remaining_resets - remaining_holes
            special_classes = 0 if special_used else 5 - cost
            maximum_extra = min(
                maximum_extra,
                (remaining_classes - reset_classes - special_classes) // 5,
            )
            if fulls + maximum_extra < full_target:
                return False

            key = (
                beta, class_mask, block_mask, resets, holes, fulls,
                full_run, segment_cap, special_used,
            )
            if key in failed:
                return False

            def try_resets():
                if resets == reset_count or full_run > 3:
                    return False
                for length in (3, 2, 1):
                    new_holes = holes + 5 - length
                    if new_holes > reset_holes:
                        continue
                    for index, target, classes, block, _ in self.rows[
                            beta, length]:
                        if classes & class_mask or block & block_mask:
                            continue
                        if visit(
                            target, class_mask | classes, block_mask | block,
                            resets + 1, new_holes, fulls, 0, 3,
                            special_used, path + (("R", index, length),),
                        ):
                            return True
                return False

            def try_special():
                if special_used:
                    return False
                for (index, target, classes, block, length,
                     start, omitted) in self.special_rows[beta, cost]:
                    if classes & class_mask or block & block_mask:
                        continue
                    if visit(
                        target, class_mask | classes, block_mask | block,
                        resets, holes, fulls, 0, 4, True,
                        path + (("S", index, length, start, omitted),),
                    ):
                        return True
                return False

            def try_full():
                if full_run == segment_cap:
                    return False
                for index, target, classes, block, _ in self.rows[beta, 5]:
                    if classes & class_mask or block & block_mask:
                        continue
                    if visit(
                        target, class_mask | classes, block_mask | block,
                        resets, holes, fulls + 1, full_run + 1, segment_cap,
                        special_used, path + (("F", index),),
                    ):
                        return True
                return False

            attempts = (
                (try_full, try_resets, try_special)
                if full_first else
                (try_resets, try_special, try_full)
            )
            if any(attempt() for attempt in attempts):
                return True
            failed.add(key)
            return False

        start_options = []
        for length in (1, 2, 3, 5):
            index, beta, classes, block, _ = self.identity[length]
            start_options.append((
                beta, classes, block, int(length != 5),
                0 if length == 5 else 5 - length,
                int(length == 5), int(length == 5),
                4 if reset_count == 0 else (3 if length != 5 else 4),
                False, (("R" if length != 5 else "F", index, length),),
            ))
        for special in self.special_identity[cost]:
            index, beta, classes, block, length, start, omitted = special
            start_options.append((
                beta, classes, block, 0, 0, 0, 0, 4, True,
                (("S", index, length, start, omitted),),
            ))
        if full_first:
            start_options.sort(key=lambda row: -row[5])
        for option in start_options:
            if visit(*option):
                return {
                    "found": True,
                    "nodes": nodes,
                    "failed_states": len(failed),
                    "witness": witness,
                }
        return {
            "found": False,
            "nodes": nodes,
            "failed_states": len(failed),
            "witness": None,
        }


def exact_frontier(search, hole_cap=15):
    rows = []
    maxima = {}
    for cost in range(1, 4):
        for resets in range((hole_cap - cost) // 2 + 1):
            for holes in range(2 * resets, 4 * resets + 1):
                if cost + holes > hole_cap:
                    continue
                class_bound = (
                    120 - (5 * resets - holes) - (5 - cost)
                ) // 5
                # With the special row alone, each of the two adjacent
                # full-row segments has the general cap four.  Every
                # ordinary reset creates one additional segment and forces
                # the two segments touching it down to cap three.  The
                # deliberately conservative universal upper bound is thus
                # 3x+8; the exact search below is responsible for rejecting
                # unattainable values (in particular, it must not assume the
                # empirically sharper +7 before proving it).
                segment_bound = 3 * resets + 8
                upper = min(class_bound, segment_bound)
                rejected_nodes = 0
                while True:
                    query = search.exists(cost, resets, holes, upper)
                    if query["found"]:
                        break
                    rejected_nodes += query["nodes"]
                    upper -= 1
                witness = search.exists(
                    cost, resets, holes, upper, full_first=True
                )
                assert witness["found"]
                key = (cost, holes, resets)
                maxima[key] = upper
                rows.append({
                    "special_cost": cost,
                    "ordinary_reset_holes": holes,
                    "ordinary_reset_count": resets,
                    "maximum_full_rows": upper,
                    "upper_rejected_nodes": rejected_nodes,
                    "witness": witness["witness"],
                })
    return maxima, rows


def load_component_capacity():
    certificate = json.loads((
        HERE / "reset_phase_capacity_certificate.json"
    ).read_text())
    values = certificate["one_trail_component_upper_by_holes_0_to_20"]
    assert len(values) == 21
    return values


def honest_row_reduction(component_capacity):
    """Bound an honest coarsened row whose other gap is elsewhere.

    With no hidden hole the restored voluntary cut is exactly an instance of
    the already-certified b=0 row.  If the other gap lies in a different
    F-block, at most u-1 holes remain effective on the (at most) two trails.
    The exact one-trail bounds give a strict convolution bound in every such
    case.
    """

    records = []
    for r in range(16):
        holes = 15 - r
        components = 27 - r
        if holes:
            effective = holes - 1
            hidden_bound = max(
                component_capacity[left]
                + component_capacity[effective - left]
                for left in range(effective + 1)
            )
            assert hidden_bound < components
            status = "hidden-different-block-strict-or-b0"
        else:
            effective = None
            hidden_bound = None
            status = "no-hole-b0-only"
        records.append({
            "r": r,
            "holes": holes,
            "required_components": components,
            "effective_holes_if_hidden_elsewhere": effective,
            "two_trail_bound_if_hidden_elsewhere": hidden_bound,
            "status": status,
        })
    return records


def global_bounds(maxima, component_capacity):
    result = []
    for r in range(16):
        holes = 15 - r
        needed = 27 - r
        choices = []
        for key, fulls in maxima.items():
            cost, reset_holes, resets = key
            remaining = holes - cost - reset_holes
            if remaining < 0:
                continue
            value = fulls + resets + 1 + component_capacity[remaining]
            choices.append((value, key))
        if not choices:
            best = -1
            keys = []
        else:
            best = max(value for value, _ in choices)
            keys = sorted(key for value, key in choices if value == best)
        result.append({
            "r": r,
            "holes": holes,
            "required_components": needed,
            "defective_component_bound": best,
            "maximizing_keys": [list(key) for key in keys],
            "strict": best < needed,
        })
    return result


def run_audit():
    search = InteriorCapacitySearch()
    maxima, rows = exact_frontier(search)
    component_capacity = load_component_capacity()
    bounds = global_bounds(maxima, component_capacity)
    honest = honest_row_reduction(component_capacity)
    reset_path = HERE / "reset_phase_capacity_certificate.json"
    base_path = HERE / "frontier_m3_sharp_pair_payload_certificate.json"
    base = json.loads(base_path.read_text())
    assert base["format"] == (
        "frontier-m3-sharp-pair-payload-certificate-v1"
    )
    assert base["solutions"] == 0
    assert all(row["strict"] for row in bounds)
    return {
        "format": "frontier-m3-b1-weighted-phase-certificate-v1",
        "frontier": rows,
        "ordinary_component_capacity": component_capacity[:16],
        "global_bounds": bounds,
        "honest_row_reduction": honest,
        "dependency_certificates": {
            "reset_phase_capacity_sha256": hashlib.sha256(
                reset_path.read_bytes()
            ).hexdigest(),
            "m3_b0_sha256": hashlib.sha256(
                base_path.read_bytes()
            ).hexdigest(),
            "m3_b0_format": base["format"],
            "m3_b0_solutions": base["solutions"],
        },
        "strict_r": [row["r"] for row in bounds if row["strict"]],
        "source_sha256": hashlib.sha256(
            pathlib.Path(__file__).read_bytes()
        ).hexdigest(),
        "solutions": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate")
    parser.add_argument("--summary-only", action="store_true")
    args = parser.parse_args()
    result = run_audit()
    if args.certificate:
        pathlib.Path(args.certificate).write_text(
            json.dumps(result, indent=2, sort_keys=True) + "\n"
        )
    if not args.summary_only:
        print(json.dumps(result, indent=2, sort_keys=True))
    print(
        "M3_B1_WEIGHTED_PHASE_OK",
        "frontier_rows", len(result["frontier"]),
        "bounds", [row["defective_component_bound"]
                   for row in result["global_bounds"]],
        "strict_r", result["strict_r"],
    )


if __name__ == "__main__":
    main()
