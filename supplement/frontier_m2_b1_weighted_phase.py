#!/usr/bin/env python3
"""Weighted phase frontier for the m=2,a=0,b=1,h=1 row.

When the two chains in the uniquely broken T-cycle are coarsened, the
resulting distinguished interval can contain holes from the other gap if the
two gaps lie in the same F-block.  Such positions must not be charged as
selected rotation classes.  This checker enumerates one distinguished
*defective* row with a contiguous omitted class interval, together with all
ordinary reset rows and full rows on its macrotrail.  It records exact full
capacity by real hole weight and proves that this mask-defective case cannot
reach k=26-r components for any 0<=r<=10.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import pathlib
import subprocess
import sys

from frontier_m2_r0_templates import TemplateModel


IDENTITY = tuple(range(6))


class WeightedModel:
    def __init__(self):
        self.model = TemplateModel()
        self.full_masks = []
        for candidate in self.model.candidates:
            self.full_masks.append(sum(
                1 << state_class for state_class in candidate["covered"]
            ))
        self.queries = 0
        self.nodes = 0

    def candidate_mask(self, candidate_index, token):
        length, omitted_start, omitted_count = token
        candidate = self.model.candidates[candidate_index]
        if len(candidate["states"]) != length:
            return None
        if omitted_count == 0:
            return self.full_masks[candidate_index]
        covered = candidate["covered"]
        if (omitted_start < 0
                or omitted_start + omitted_count > len(covered)):
            return None
        retained = (
            covered[:omitted_start]
            + covered[omitted_start + omitted_count:]
        )
        if not retained:
            return None
        return sum(1 << state_class for state_class in retained)

    def exists(self, tokens):
        tokens = tuple(tokens)
        self.queries += 1

        def visit(position, required_alpha, class_mask, block_mask):
            self.nodes += 1
            if position == len(tokens):
                return True
            for candidate_index in self.model.by_alpha[required_alpha]:
                candidate = self.model.candidates[candidate_index]
                selected_mask = self.candidate_mask(
                    candidate_index, tokens[position]
                )
                if selected_mask is None:
                    continue
                block_bit = 1 << candidate["block"]
                if block_bit & block_mask or selected_mask & class_mask:
                    continue
                if visit(
                    position + 1,
                    self.model.labels[candidate_index][1],
                    class_mask | selected_mask,
                    block_mask | block_bit,
                ):
                    return True
            return False

        result = False
        for candidate_index, candidate in enumerate(self.model.candidates):
            if candidate["states"][0] != IDENTITY:
                continue
            selected_mask = self.candidate_mask(candidate_index, tokens[0])
            if selected_mask is None:
                continue
            if visit(
                1,
                self.model.labels[candidate_index][1],
                selected_mask,
                1 << candidate["block"],
            ):
                result = True
                break
        return result

    def enumerate_paths(self, tokens):
        """Enumerate normalized paths, retaining exact candidate indices."""

        tokens = tuple(tokens)
        result = []

        def visit(position, required_alpha, class_mask, block_mask, path):
            if position == len(tokens):
                result.append(tuple(path))
                return
            for candidate_index in self.model.by_alpha[required_alpha]:
                candidate = self.model.candidates[candidate_index]
                selected_mask = self.candidate_mask(
                    candidate_index, tokens[position]
                )
                if selected_mask is None:
                    continue
                block_bit = 1 << candidate["block"]
                if block_bit & block_mask or selected_mask & class_mask:
                    continue
                visit(
                    position + 1,
                    self.model.labels[candidate_index][1],
                    class_mask | selected_mask,
                    block_mask | block_bit,
                    path + (candidate_index,),
                )

        for candidate_index, candidate in enumerate(self.model.candidates):
            if candidate["states"][0] != IDENTITY:
                continue
            selected_mask = self.candidate_mask(candidate_index, tokens[0])
            if selected_mask is None:
                continue
            visit(
                1,
                self.model.labels[candidate_index][1],
                selected_mask,
                1 << candidate["block"],
                (candidate_index,),
            )
        return tuple(result)


def tokens_from_segments(segments, disruptors):
    tokens = []
    for full_count, disruptor in zip(segments, disruptors):
        tokens.extend([(5, 0, 0)] * full_count)
        tokens.append(disruptor)
    tokens.extend([(5, 0, 0)] * segments[-1])
    return tuple(tokens)


def weighted_frontier(model, only_type=None, only_reset_count=None):
    """Exact maximum full count keyed by (special cost, reset cost, count)."""

    maxima = {}
    witnesses = {}
    patterns = 0
    special_types = 0
    segment_options = {}
    for special_length in range(2, 6):
        for omitted_count in range(1, special_length):
            if (only_type is not None
                    and only_type != (special_length, omitted_count)):
                continue
            special_cost = 5 - special_length + omitted_count
            if special_cost > 10:
                continue
            special_types += 1
            max_resets = (10 - special_cost) // 2
            for reset_count in range(max_resets + 1):
                if (only_reset_count is not None
                        and reset_count != only_reset_count):
                    continue
                for reset_lengths in itertools.product(
                        (1, 2, 3), repeat=reset_count):
                    reset_cost = sum(5 - length for length in reset_lengths)
                    if special_cost + reset_cost > 10:
                        continue
                    key = (special_cost, reset_cost, reset_count)
                    maxima.setdefault(key, -1)
                    for special_position in range(reset_count + 1):
                        raw = [(length, 0, 0) for length in reset_lengths]
                        raw.insert(special_position, None)
                        for omitted_start in range(
                                special_length - omitted_count + 1):
                            special = (
                                special_length, omitted_start, omitted_count
                            )
                            disruptors = tuple(
                                special if token is None else token
                                for token in raw
                            )
                            # Five consecutive full rows are impossible.
                            # If a full segment touches an ordinary reset,
                            # the audited end/reset lemma sharpens 4 to 3.
                            segment_caps = []
                            for segment in range(reset_count + 2):
                                adjacent = disruptors[
                                    max(0, segment - 1):
                                    min(len(disruptors), segment + 1)
                                ]
                                touches_reset = any(
                                    token[2] == 0 and token[0] <= 3
                                    for token in adjacent
                                )
                                segment_caps.append(3 if touches_reset else 4)
                            caps_key = tuple(segment_caps)
                            if caps_key not in segment_options:
                                options = itertools.product(*(
                                    range(cap + 1) for cap in segment_caps
                                ))
                                segment_options[caps_key] = tuple(sorted(
                                    options, key=sum, reverse=True
                                ))
                            for segments in segment_options[caps_key]:
                                full_count = sum(segments)
                                if full_count <= maxima[key]:
                                    continue
                                patterns += 1
                                tokens = tokens_from_segments(
                                    segments, disruptors
                                )
                                if not model.exists(tokens):
                                    continue
                                maxima[key] = full_count
                                witnesses[key] = {
                                    "special_length": special_length,
                                    "omitted_count": omitted_count,
                                    "omitted_start": omitted_start,
                                    "special_position": special_position,
                                    "reset_lengths": list(reset_lengths),
                                    "segments": list(segments),
                                }
    assert all(value >= 0 for value in maxima.values())
    return maxima, witnesses, {
        "special_types": special_types,
        "candidate_patterns": patterns,
        "existence_queries": model.queries,
        "search_nodes": model.nodes,
    }


def worker_payload(special_length, omitted_count, reset_count):
    model = WeightedModel()
    reset_filter = None if reset_count < 0 else reset_count
    maxima, witnesses, enumeration = weighted_frontier(
        model,
        (special_length, omitted_count),
        reset_filter,
    )
    return {
        "frontier": [
            {
                "key": list(key),
                "maximum": maxima[key],
                "witness": witnesses[key],
            }
            for key in sorted(maxima)
        ],
        "enumeration": enumeration,
    }


def parallel_weighted_frontier():
    """Run bounded workers so every deterministic phase job stays small."""

    specifications = [
        (2, 1, -1),
        (3, 1, -1), (3, 2, -1),
        (4, 1, -1), (4, 2, -1), (4, 3, -1),
        (5, 2, -1), (5, 3, -1), (5, 4, -1),
    ]
    # The (5,1) type has the largest admissible hole budget.  Splitting its
    # five reset counts makes the certificate reproducible on modest hosts.
    specifications.extend((5, 1, reset_count) for reset_count in range(5))

    maxima = {}
    witnesses = {}
    totals = collections.Counter()
    worker_records = []
    for special_length, omitted_count, reset_count in specifications:
        command = [
            sys.executable,
            "-B",
            str(pathlib.Path(__file__).resolve()),
            "--worker",
            str(special_length),
            str(omitted_count),
            str(reset_count),
        ]
        completed = subprocess.run(
            command, check=True, capture_output=True, text=True
        )
        payload = json.loads(completed.stdout)
        for name, value in payload["enumeration"].items():
            totals[name] += value
        for row in payload["frontier"]:
            key = tuple(row["key"])
            if key not in maxima or row["maximum"] > maxima[key]:
                maxima[key] = row["maximum"]
                witnesses[key] = row["witness"]
        worker_records.append({
            "special_length": special_length,
            "omitted_count": omitted_count,
            "reset_count": reset_count,
            "frontier_rows": len(payload["frontier"]),
            "candidate_patterns": payload["enumeration"][
                "candidate_patterns"
            ],
        })
    return maxima, witnesses, {
        "worker_count": len(specifications),
        "workers": worker_records,
        "totals": dict(sorted(totals.items())),
    }


def global_bounds(maxima):
    """Combine the special trail with two ordinary reset-bounded trails."""

    records = []
    for r in range(11):
        holes = 10 - r
        components = 26 - r
        best = -1
        best_keys = []
        # The two ordinary trails contribute at most 8+2X full rows.  If
        # their reset count is X and J remaining holes are loops, their
        # contribution 3X+J is maximized as floor(3H/2), where H is the
        # residual hole budget.  The special trail contributes its audited
        # full rows, its reset rows, and the one special component itself.
        for key, special_full in maxima.items():
            special_cost, reset_cost, reset_count = key
            remaining = holes - special_cost - reset_cost
            if remaining < 0:
                continue
            bound = (
                special_full + 9 + reset_count
                + (3 * remaining) // 2
            )
            if bound > best:
                best = bound
                best_keys = [key]
            elif bound == best:
                best_keys.append(key)
        if holes == 0:
            # A mask-defective row contains at least one hidden hole.
            assert best == -1
            status = "vacuous-no-hole"
        elif best < components:
            status = "strictly-eliminated"
        else:
            assert r in (0, 1) and best == components
            status = "sharp-endpoint-audit-required"
        records.append({
            "r": r,
            "holes": holes,
            "required_components": components,
            "defective_row_component_bound": best,
            "maximizing_keys": [list(key) for key in sorted(best_keys)],
            "status": status,
        })
    return records


def audit_sharp_endpoint_cases(model, maxima, bounds):
    """Every r=0,1 equality trail puts a hidden hole at an endpoint."""

    equality_keys = {
        tuple(key)
        for record in bounds
        if record["status"] == "sharp-endpoint-audit-required"
        for key in record["maximizing_keys"]
    }
    records = []
    normalized_trails = 0
    interior_trails = 0
    for key in sorted(equality_keys):
        special_cost, reset_cost, reset_count = key
        target_full = maxima[key]
        configurations = 0
        trails = 0
        offsets = collections.Counter()
        for special_length in range(2, 6):
            for omitted_count in range(1, special_length):
                if 5 - special_length + omitted_count != special_cost:
                    continue
                for reset_lengths in itertools.product(
                        (1, 2, 3), repeat=reset_count):
                    if sum(5 - value for value in reset_lengths) != reset_cost:
                        continue
                    for special_position in range(reset_count + 1):
                        raw = [(value, 0, 0) for value in reset_lengths]
                        raw.insert(special_position, None)
                        for omitted_start in range(
                                special_length - omitted_count + 1):
                            special = (
                                special_length, omitted_start, omitted_count
                            )
                            disruptors = tuple(
                                special if token is None else token
                                for token in raw
                            )
                            segment_caps = []
                            for segment in range(reset_count + 2):
                                adjacent = disruptors[
                                    max(0, segment - 1):
                                    min(len(disruptors), segment + 1)
                                ]
                                touches_reset = any(
                                    token[2] == 0 and token[0] <= 3
                                    for token in adjacent
                                )
                                segment_caps.append(
                                    3 if touches_reset else 4
                                )
                            for segments in itertools.product(*(
                                    range(cap + 1)
                                    for cap in segment_caps)):
                                if sum(segments) != target_full:
                                    continue
                                tokens = tokens_from_segments(
                                    segments, disruptors
                                )
                                paths = model.enumerate_paths(tokens)
                                if not paths:
                                    continue
                                configurations += 1
                                trails += len(paths)
                                offsets[
                                    (special_length,
                                     omitted_start,
                                     omitted_count)
                                ] += len(paths)
                                is_interior = (
                                    omitted_start > 0
                                    and omitted_start + omitted_count
                                    < special_length
                                )
                                if is_interior:
                                    interior_trails += len(paths)
        assert configurations and trails
        records.append({
            "key": list(key),
            "maximum_full_rows": target_full,
            "sharp_configurations": configurations,
            "normalized_trails": trails,
            "omission_offsets": [
                {
                    "special_length": offset[0],
                    "omitted_start": offset[1],
                    "omitted_count": offset[2],
                    "trails": count,
                }
                for offset, count in sorted(offsets.items())
            ],
        })
        normalized_trails += trails
    # In a genuine two-gap component, both states adjacent to either gap are
    # selected.  Hence the hidden gap must be strictly interior to the
    # retained complementary interval.  The exhaustive equality list has no
    # such trail.
    assert interior_trails == 0
    return {
        "equality_keys": len(equality_keys),
        "cases": records,
        "normalized_trails": normalized_trails,
        "structurally_valid_interior_omissions": interior_trails,
        "solutions": 0,
    }


def honest_row_reduction():
    """Arithmetic for coarsened rows whose interval contains no hidden hole."""

    records = []
    for r in range(11):
        holes = 10 - r
        components = 26 - r
        reset_bound = 12 + (3 * holes) // 2
        if r >= 3:
            assert components > reset_bound
            status = "reset-bound-contradiction"
            one_hidden_bound = None
        else:
            # A hidden hole gap in a different block is not in the retained
            # interval, so the effective base-row hole count is at most u-1.
            one_hidden_bound = 12 + (3 * (holes - 1)) // 2
            assert components > one_hidden_bound
            status = "no-hidden-hole-reduces-to-b0-certificate"
        records.append({
            "r": r,
            "holes": holes,
            "components": components,
            "reset_bound_with_all_holes": reset_bound,
            "reset_bound_with_one_hidden_hole": one_hidden_bound,
            "status": status,
        })
    return records


def run_audit():
    model = WeightedModel()
    maxima, witnesses, enumeration = parallel_weighted_frontier()
    bounds = global_bounds(maxima)
    sharp = audit_sharp_endpoint_cases(model, maxima, bounds)
    honest = honest_row_reduction()

    # Once the coarsened row contains no hidden hole, all distinguished rows
    # are honest selected intervals.  If any hole were hidden in a different
    # block, the effective-hole reset bound would be strictly too small for
    # r=0,1,2.  Thus the remaining sharp cases are exactly the already-audited
    # b=0 base configurations.
    from frontier_m2_r0_templates import run_audit as audit_r0
    from frontier_m2_r12_joined_templates import run_audit as audit_r12
    r0_result = audit_r0()
    r12_result = audit_r12()
    assert r0_result["solutions"] == r12_result["solutions"] == 0
    table = [
        {
            "special_cost": key[0],
            "ordinary_reset_cost": key[1],
            "ordinary_reset_count": key[2],
            "maximum_full_rows": maxima[key],
            "witness": witnesses[key],
        }
        for key in sorted(maxima)
    ]
    return {
        "format": "frontier-m2-b1-weighted-phase-certificate-v1",
        "enumeration": enumeration,
        "frontier": table,
        "global_bounds": bounds,
        "sharp_endpoint_audit": sharp,
        "honest_row_reduction": honest,
        "nondefective_base_certificates": {
            "r0_format": r0_result["format"],
            "r0_solutions": r0_result["solutions"],
            "r12_format": r12_result["format"],
            "r12_solutions": r12_result["solutions"],
        },
        "source_sha256": hashlib.sha256(
            pathlib.Path(__file__).read_bytes()
        ).hexdigest(),
        "solutions": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate")
    parser.add_argument(
        "--worker", nargs=3, type=int,
        metavar=("LENGTH", "OMITTED", "RESETS"),
    )
    args = parser.parse_args()
    if args.worker is not None:
        print(json.dumps(worker_payload(*args.worker), sort_keys=True))
        return 0
    result = run_audit()
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.certificate:
        path = pathlib.Path(args.certificate)
        path.write_text(rendered)
    print(rendered, end="")
    print(
        "M2_B1_WEIGHTED_PHASE_OK",
        "frontier_rows", len(result["frontier"]),
        "patterns", result["enumeration"]["totals"]["candidate_patterns"],
        "bounds", ",".join(
            str(row["defective_row_component_bound"])
            for row in result["global_bounds"]
        ),
        "sharp_interior",
        result["sharp_endpoint_audit"][
            "structurally_valid_interior_omissions"
        ],
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
