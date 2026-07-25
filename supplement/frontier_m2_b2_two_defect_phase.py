#!/usr/bin/env python3
"""Exact phase capacities for two genuine hidden gaps in the m=2,b=2 row.

After two safe cyclic coarsenings there are at most three macrotrails.  The
only case not already covered by the b=0 and b=1 certificates has two hidden
hole runs represented in the distinguished rows.  They occur either in two
rows (on one or two trails) or together in one row.  This checker computes
the exact one-trail capacities for those three marked-row types.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import pathlib

from frontier_m2_r0_templates import IDENTITY, TemplateModel


ORDINARY_COMPONENT_BOUND = (
    4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16,
)
TWO_MARKED_EXCLUSION_THRESHOLD = {
    2: 6, 3: 8, 4: 9, 5: 11, 6: 12,
    7: 14, 8: 15, 9: 17, 10: 18,
}


def popcount(value):
    return bin(value).count("1")


class DefectCapacityModel:
    """Integer-indexed exact path search with marked selected-class masks."""

    def __init__(self):
        self.model = TemplateModel()
        self.ordinary = [[] for _ in range(120)]
        self.single = [[] for _ in range(120)]
        self.double = [[] for _ in range(120)]
        self.initial = {"ordinary": [], "single": [], "double": []}
        for index, candidate in enumerate(self.model.candidates):
            alpha, beta = self.model.labels[index]
            length = len(candidate["states"])
            block_bit = 1 << candidate["block"]
            covered = candidate["covered"]
            full_mask = sum(1 << value for value in covered)
            ordinary = {
                "index": index,
                "kind": "ordinary",
                "cost": 5 - length,
                "length": length,
                "mask": full_mask,
                "block": block_bit,
                "beta": beta,
                "omitted": [],
            }
            self.ordinary[alpha].append(ordinary)
            if candidate["states"][0] == IDENTITY:
                self.initial["ordinary"].append(ordinary)

            # One genuine hidden gap is a nonempty contiguous omission with
            # a selected position on both sides of the retained row.
            for omitted_count in range(1, length - 1):
                for omitted_start in range(
                        1, length - omitted_count):
                    retained = (
                        covered[:omitted_start]
                        + covered[omitted_start + omitted_count:]
                    )
                    row = {
                        "index": index,
                        "kind": "single",
                        "cost": 5 - length + omitted_count,
                        "length": length,
                        "mask": sum(1 << value for value in retained),
                        "block": block_bit,
                        "beta": beta,
                        "omitted": [
                            [omitted_start, omitted_count]
                        ],
                    }
                    self.single[alpha].append(row)
                    if candidate["states"][0] == IDENTITY:
                        self.initial["single"].append(row)

            # Two distinct hidden T-gap runs in one five-phase row need
            # selected endpoints and a selected separator.  Five positions
            # force the alternating S-H-S-H-S mask uniquely.
            if length == 5:
                retained = (covered[0], covered[2], covered[4])
                row = {
                    "index": index,
                    "kind": "double",
                    "cost": 2,
                    "length": 5,
                    "mask": sum(1 << value for value in retained),
                    "block": block_bit,
                    "beta": beta,
                    "omitted": [[1, 1], [3, 1]],
                }
                self.double[alpha].append(row)
                if candidate["states"][0] == IDENTITY:
                    self.initial["double"].append(row)
        assert all(len(rows) == 30 for rows in self.ordinary)
        assert all(len(rows) == 60 for rows in self.single)
        assert all(len(rows) == 6 for rows in self.double)

    @staticmethod
    def transition_run(row, full_run, left_reset):
        if row["kind"] != "ordinary":
            return 0, False
        cost = row["cost"]
        if cost == 0:
            cap = 3 if left_reset else 4
            if full_run == cap:
                return None
            return full_run + 1, left_reset
        if cost == 1:
            return 0, False
        # A segment immediately before an ordinary reset also has cap three.
        if full_run > 3:
            return None
        return 0, True

    def exists(self, mode, holes_goal, component_target):
        """Return exact threshold SAT/UNSAT and one normalized witness."""

        if mode not in ("one", "two", "double"):
            raise ValueError(mode)
        marked_goal = 1 if mode in ("one", "double") else 2
        marked_kind = "double" if mode == "double" else "single"
        minimum_marked_cost = 2 if mode == "double" else 1
        failed = set()
        nodes = 0
        witness = None

        def visit(beta, classes, blocks, marked, holes, components,
                  full_run, left_reset, path):
            nonlocal nodes, witness
            nodes += 1
            if (marked == marked_goal and holes == holes_goal
                    and components >= component_target):
                witness = path
                return True
            if marked > marked_goal or holes > holes_goal:
                return False
            marked_left = marked_goal - marked
            holes_left = holes_goal - holes
            minimum_cost = marked_left * minimum_marked_cost
            if holes_left < minimum_cost:
                return False

            rows_needed = max(component_target - components, marked_left)
            available_classes = 120 - popcount(classes)
            if 5 * rows_needed - holes_left > available_classes:
                return False
            extra_disruptors = marked_left + holes_left - minimum_cost
            current_cap = 3 if left_reset else 4
            maximum_extra_rows = (
                current_cap - full_run + 5 * extra_disruptors
            )
            if components + maximum_extra_rows < component_target:
                return False

            key = (
                beta, classes, blocks, marked, holes,
                min(components, component_target), full_run, left_reset,
            )
            if key in failed:
                return False

            choices = []
            if marked < marked_goal:
                choices.extend(
                    row for row in (
                        self.double[beta] if marked_kind == "double"
                        else self.single[beta]
                    )
                    if holes + row["cost"] <= holes_goal
                )
            choices.extend(
                row for row in self.ordinary[beta]
                if holes + row["cost"] <= holes_goal
            )
            # Marked rows and positive-cost ordinary rows expose the rigid
            # part of the search before cost-zero full extensions.
            choices.sort(key=lambda row: (
                row["kind"] == "ordinary" and row["cost"] == 0,
                row["cost"], row["index"], row["omitted"],
            ))
            for row in choices:
                if classes & row["mask"] or blocks & row["block"]:
                    continue
                run = self.transition_run(row, full_run, left_reset)
                if run is None:
                    continue
                new_marked = marked + int(row["kind"] == marked_kind)
                if visit(
                        row["beta"], classes | row["mask"],
                        blocks | row["block"], new_marked,
                        holes + row["cost"], components + 1,
                        run[0], run[1], path + ({
                            "candidate": row["index"],
                            "kind": row["kind"],
                            "cost": row["cost"],
                            "length": row["length"],
                            "omitted": row["omitted"],
                        },)):
                    return True
            failed.add(key)
            return False

        initial_rows = list(self.initial[marked_kind]) + list(
            self.initial["ordinary"]
        )
        initial_rows.sort(key=lambda row: (
            row["kind"] == "ordinary" and row["cost"] == 0,
            row["cost"], row["index"], row["omitted"],
        ))
        found = False
        for row in initial_rows:
            if row["cost"] > holes_goal:
                continue
            run = self.transition_run(row, 0, False)
            if run is None:
                continue
            marked = int(row["kind"] == marked_kind)
            if visit(
                    row["beta"], row["mask"], row["block"], marked,
                    row["cost"], 1, run[0], run[1], ({
                        "candidate": row["index"],
                        "kind": row["kind"],
                        "cost": row["cost"],
                        "length": row["length"],
                        "omitted": row["omitted"],
                    },)):
                found = True
                break
        return {
            "found": found,
            "nodes": nodes,
            "failed_states": len(failed),
            "witness": list(witness) if witness is not None else None,
        }

def abstract_coarsening_audit():
    """Exhaust the relative orders for one 3-chain or two 2-chain cycles."""

    arrangements = 0
    safe_first_moves = 0
    for groups in (((0, 1, 2),), ((0, 1), (2, 3))):
        edges = tuple(edge for group in groups for edge in group)
        for order in itertools.permutations(edges):
            position = {edge: index for index, edge in enumerate(order)}
            safe = []
            for group_index, group in enumerate(groups):
                for index, left in enumerate(group):
                    right = group[(index + 1) % len(group)]
                    if position[left] < position[right]:
                        safe.append((group_index, left, right))
            assert safe
            arrangements += 1
            safe_first_moves += len(safe)
    # After any safe merge the current edges still form cyclic outer-endpoint
    # intervals.  audit_m0_frontier_surgery.py exhausts arbitrary trail
    # covers of two through five such intervals, so its safe-pair lemma
    # applies again to the second merge.  Each merge raises trail count by at
    # most one: one initial trail therefore gives at most three.
    return {
        "initial_relative_orders": arrangements,
        "safe_first_moves": safe_first_moves,
        "merges": 2,
        "initial_trails": 1,
        "maximum_final_trails": 3,
        "second_merge_covered_by_general_cyclic_order_audit": True,
    }


def b1_one_special_upper():
    path = pathlib.Path("frontier_m2_b1_weighted_phase_certificate.json")
    certificate = json.loads(path.read_text())
    assert certificate["format"] == (
        "frontier-m2-b1-weighted-phase-certificate-v1"
    )
    assert certificate["solutions"] == 0
    frontier = {
        (
            row["special_cost"], row["ordinary_reset_cost"],
            row["ordinary_reset_count"],
        ): row["maximum_full_rows"]
        for row in certificate["frontier"]
    }
    capacity = [-1] * 11
    keys = [[] for _ in range(11)]
    for holes in range(11):
        for (special_cost, reset_cost, resets), fulls in frontier.items():
            if special_cost + reset_cost > holes:
                continue
            value = (
                fulls + 1 + resets
                + holes - special_cost - reset_cost
            )
            if value > capacity[holes]:
                capacity[holes] = value
                keys[holes] = [[special_cost, reset_cost, resets]]
            elif value == capacity[holes]:
                keys[holes].append([special_cost, reset_cost, resets])
    sharp = {
        tuple(row["key"]): row
        for row in certificate["sharp_endpoint_audit"]["cases"]
    }
    endpoint_cases = {
        key: sharp[key] for key in ((1, 2, 1), (1, 4, 2))
    }
    assert endpoint_cases[1, 2, 1]["maximum_full_rows"] == 6
    assert endpoint_cases[1, 4, 2]["maximum_full_rows"] == 8
    expected_offsets = [
        {
            "special_length": 5, "omitted_start": 0,
            "omitted_count": 1, "trails": 2,
        },
        {
            "special_length": 5, "omitted_start": 4,
            "omitted_count": 1, "trails": 2,
        },
    ]
    assert all(
        row["omission_offsets"] == expected_offsets
        for row in endpoint_cases.values()
    )
    return capacity, keys, {
        "path": str(path),
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "separate_trail_endpoint_cases": {
            ",".join(map(str, key)): row
            for key, row in endpoint_cases.items()
        },
    }


def ordinary_pair_bound(holes):
    return max(
        ORDINARY_COMPONENT_BOUND[left]
        + ORDINARY_COMPONENT_BOUND[holes - left]
        for left in range(holes + 1)
    )


def arithmetic(two_marked_records):
    assert set(two_marked_records) == {"two", "double"}
    assert all(len(rows) == 9 for rows in two_marked_records.values())
    one_capacity, one_keys, dependency = b1_one_special_upper()
    threshold_upper = {
        holes: TWO_MARKED_EXCLUSION_THRESHOLD[holes] - 1
        for holes in TWO_MARKED_EXCLUSION_THRESHOLD
    }
    for marked_holes, threshold in TWO_MARKED_EXCLUSION_THRESHOLD.items():
        expected = min(
            16 + total_holes
            - ordinary_pair_bound(total_holes - marked_holes)
            for total_holes in range(marked_holes, 11)
        )
        assert threshold == expected
    rows = []
    for r in range(11):
        holes = 10 - r
        required = 26 - r

        separate = -1
        separate_splits = []
        for left in range(1, holes):
            for right in range(1, holes - left + 1):
                rest = holes - left - right
                value = (
                    one_capacity[left] + one_capacity[right]
                    + ORDINARY_COMPONENT_BOUND[rest]
                )
                if value > separate:
                    separate = value
                    separate_splits = [[left, right, rest]]
                elif value == separate:
                    separate_splits.append([left, right, rest])

        same = -1
        same_splits = []
        for marked_holes in range(2, holes + 1):
            value = (
                threshold_upper[marked_holes]
                + ordinary_pair_bound(holes - marked_holes)
            )
            if value > same:
                same = value
                same_splits = [[marked_holes, holes - marked_holes]]
            elif value == same:
                same_splits.append([marked_holes, holes - marked_holes])

        separate_status = (
            "vacuous" if separate < 0 else
            "strict" if separate < required else
            "endpoint-equality-impossible"
        )
        assert separate <= required
        if separate == required:
            assert r == 0
            assert separate_splits == [
                [3, 3, 4], [3, 5, 2], [5, 3, 2], [5, 5, 0]
            ]
            # Every marked trail uses one of the b1 sharp keys (1,2,1) or
            # (1,4,2); all their omissions touch an endpoint.
            endpoint_keys = {(1, 2, 1), (1, 4, 2)}
            for left, right, _ in separate_splits:
                assert one_keys[left] and one_keys[right]
                assert all(tuple(key) in endpoint_keys
                           for key in one_keys[left] + one_keys[right])
        assert same < required or same < 0
        rows.append({
            "r": r,
            "holes": holes,
            "required_components": required,
            "two_rows_separate_trails_bound": separate,
            "two_rows_separate_trails_maximizing_splits": separate_splits,
            "two_rows_separate_trails_status": separate_status,
            "two_rows_same_trail_bound": same,
            "two_rows_same_trail_maximizing_splits": same_splits,
            "one_double_row_bound": same,
            "one_double_row_maximizing_splits": same_splits,
            "same_or_double_status": "vacuous" if same < 0 else "strict",
        })

    # Zero represented hidden gaps: an absent genuine hole lowers the
    # effective ordinary budget by at least one; otherwise restoring the two
    # artificial cuts is exactly the certified b=0 instance.  One represented
    # hidden gap is exactly the certified b=1 defective-row relaxation.
    reductions = []
    b1_bounds = {
        row["r"]: row for row in json.loads(pathlib.Path(
            dependency["path"]
        ).read_text())["global_bounds"]
    }
    for r in range(11):
        holes = 10 - r
        required = 26 - r
        effective = holes - 1
        absent_hole_bound = (
            12 + (3 * effective) // 2 if effective >= 0 else -1
        )
        assert absent_hole_bound < required
        reductions.append({
            "r": r,
            "zero_visible_hidden_gaps": (
                "strict effective-hole bound if a genuine gap is absent; "
                "otherwise exact certified b=0 instance"
            ),
            "absent_hole_component_bound": absent_hole_bound,
            "one_visible_hidden_gap": (
                "certified b=1 weighted defective-row relaxation"
            ),
            "b1_defective_row_bound": b1_bounds[r][
                "defective_row_component_bound"
            ],
            "b1_status": b1_bounds[r]["status"],
        })
    return rows, reductions, dependency


def run_audit():
    model = DefectCapacityModel()
    records = {mode: [] for mode in ("two", "double")}
    for holes, target in TWO_MARKED_EXCLUSION_THRESHOLD.items():
        for mode in records:
            result = model.exists(mode, holes, target)
            assert not result["found"]
            records[mode].append({
                "holes": holes,
                "excluded_component_threshold": target,
                "proved_component_upper": target - 1,
                "nodes": result["nodes"],
                "failed_states": result["failed_states"],
            })
    bounds, reductions, dependency = arithmetic(records)
    return {
        "format": "frontier-m2-b2-two-defect-phase-certificate-v1",
        "coarsening_audit": abstract_coarsening_audit(),
        "ordinary_component_bound_0_to_10": list(
            ORDINARY_COMPONENT_BOUND
        ),
        "two_hidden_gap_threshold_audit": records,
        "global_bounds": bounds,
        "zero_and_one_hidden_gap_reductions": reductions,
        "b1_certificate_dependency": dependency,
        "source_sha256": hashlib.sha256(
            pathlib.Path(__file__).read_bytes()
        ).hexdigest(),
        "solutions": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate")
    parser.add_argument("--summary-only", action="store_true")
    parser.add_argument("--query", nargs=3, metavar=("MODE", "HOLES", "ROWS"))
    args = parser.parse_args()
    if args.query:
        mode, holes, rows = args.query
        result = DefectCapacityModel().exists(mode, int(holes), int(rows))
        print(json.dumps(result, indent=2, sort_keys=True))
        return 0
    result = run_audit()
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.certificate:
        pathlib.Path(args.certificate).write_text(rendered)
    if not args.summary_only:
        print(rendered, end="")
    print(
        "M2_B2_TWO_DEFECT_PHASE_OK",
        "two_thresholds", [
            row["excluded_component_threshold"]
            for row in result["two_hidden_gap_threshold_audit"]["two"]
        ],
        "double_thresholds", [
            row["excluded_component_threshold"]
            for row in result["two_hidden_gap_threshold_audit"]["double"]
        ],
        "bounds", [
            max(
                row["two_rows_separate_trails_bound"],
                row["two_rows_same_trail_bound"],
                row["one_double_row_bound"],
            ) for row in result["global_bounds"]
        ],
        "solutions", result["solutions"],
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
