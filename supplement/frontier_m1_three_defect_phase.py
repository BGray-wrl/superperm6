#!/usr/bin/env python3
"""Three-hidden-gap phase audit for the two active m=1 rows.

The one- and two-marked-row cases are already certified by the b=1 and b=2
weighted checkers.  This program supplies the only missing one-trail queries:
three singly marked rows, or one double-marked plus one singly marked row,
with at most five total holes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib

from frontier_m2_b2_two_defect_phase import (
    DefectCapacityModel,
    b1_one_special_upper,
)


HERE = pathlib.Path(__file__).resolve().parent
B = (4, 5, 7, 8, 10, 11)


def popcount(value):
    return bin(value).count("1")


def exists_three(model, mode, holes_goal, component_target):
    if mode == "three-single":
        single_goal, double_goal = 3, 0
    elif mode == "double-plus-single":
        single_goal, double_goal = 1, 1
    else:
        raise ValueError(mode)

    failed = set()
    nodes = 0
    witness = None

    def visit(beta, classes, blocks, singles, doubles, holes,
              components, full_run, left_reset, path):
        nonlocal nodes, witness
        nodes += 1
        if (singles == single_goal and doubles == double_goal
                and holes == holes_goal
                and components >= component_target):
            witness = path
            return True
        if (singles > single_goal or doubles > double_goal
                or holes > holes_goal):
            return False
        single_left = single_goal - singles
        double_left = double_goal - doubles
        holes_left = holes_goal - holes
        minimum_cost = single_left + 2 * double_left
        if holes_left < minimum_cost:
            return False

        marked_left = single_left + double_left
        rows_needed = max(component_target - components, marked_left)
        if 5 * rows_needed - holes_left > 120 - popcount(classes):
            return False
        # Every positive-cost future row consumes at least one remaining
        # hole and can create at most one new full segment.  Charging five
        # possible components per remaining hole is deliberately generous.
        current_cap = 3 if left_reset else 4
        if (components + current_cap - full_run + 5 * holes_left
                < component_target):
            return False

        key = (
            beta, classes, blocks, singles, doubles, holes,
            min(components, component_target), full_run, left_reset,
        )
        if key in failed:
            return False

        choices = []
        if singles < single_goal:
            choices.extend(
                row for row in model.single[beta]
                if holes + row["cost"] <= holes_goal
            )
        if doubles < double_goal:
            choices.extend(
                row for row in model.double[beta]
                if holes + row["cost"] <= holes_goal
            )
        choices.extend(
            row for row in model.ordinary[beta]
            if holes + row["cost"] <= holes_goal
        )
        choices.sort(key=lambda row: (
            row["kind"] == "ordinary" and row["cost"] == 0,
            row["cost"], row["kind"], row["index"], row["omitted"],
        ))
        for row in choices:
            if classes & row["mask"] or blocks & row["block"]:
                continue
            run = model.transition_run(row, full_run, left_reset)
            if run is None:
                continue
            new_singles = singles + int(row["kind"] == "single")
            new_doubles = doubles + int(row["kind"] == "double")
            if visit(
                    row["beta"], classes | row["mask"],
                    blocks | row["block"], new_singles, new_doubles,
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

    initial = []
    if single_goal:
        initial.extend(model.initial["single"])
    if double_goal:
        initial.extend(model.initial["double"])
    initial.extend(model.initial["ordinary"])
    initial.sort(key=lambda row: (
        row["kind"] == "ordinary" and row["cost"] == 0,
        row["cost"], row["kind"], row["index"], row["omitted"],
    ))
    found = False
    for row in initial:
        if row["cost"] > holes_goal:
            continue
        run = model.transition_run(row, 0, False)
        if run is None:
            continue
        if visit(
                row["beta"], row["mask"], row["block"],
                int(row["kind"] == "single"),
                int(row["kind"] == "double"), row["cost"], 1,
                run[0], run[1], ({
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


def convolution(trails, holes):
    if trails == 0:
        return 0 if holes == 0 else -10**6
    return max(
        B[left] + convolution(trails - 1, holes - left)
        for left in range(holes + 1)
    )


def run_audit():
    model = DefectCapacityModel()
    queries = []
    for mode in ("three-single", "double-plus-single"):
        for holes in range(3, 6):
            target = B[holes] + 1
            result = exists_three(model, mode, holes, target)
            assert not result["found"]
            queries.append({
                "mode": mode,
                "holes": holes,
                "excluded_components": target,
                "proved_component_upper": B[holes],
                "nodes": result["nodes"],
                "failed_states": result["failed_states"],
            })

    one_capacity, _, b1_dependency = b1_one_special_upper()
    assert all(one_capacity[holes] <= B[holes]
               for holes in range(1, 6))

    b2_path = HERE / "frontier_m2_b2_two_defect_phase_certificate.json"
    b2 = json.loads(b2_path.read_text())
    assert b2["format"] == (
        "frontier-m2-b2-two-defect-phase-certificate-v1"
    )
    two_upper = {}
    for mode in ("two", "double"):
        for row in b2["two_hidden_gap_threshold_audit"][mode]:
            holes = row["holes"]
            if holes <= 5:
                assert row["proved_component_upper"] <= B[holes]
                two_upper[mode, holes] = row[
                    "proved_component_upper"
                ]

    ordinary = [convolution(4, holes) for holes in range(6)]
    required = [20 + holes for holes in range(6)]
    assert all(left < right for left, right in zip(ordinary, required))
    return {
        "format": "frontier-m1-three-defect-phase-certificate-v1",
        "ordinary_component_bound_0_to_5": list(B),
        "three_gap_one_trail_queries": queries,
        "one_gap_one_trail_upper_1_to_5": one_capacity[1:6],
        "two_gap_one_trail_certified_upper": [
            {
                "mode": mode,
                "holes": holes,
                "upper": two_upper[mode, holes],
            }
            for mode in ("two", "double")
            for holes in range(2, 6)
        ],
        "four_trail_ordinary_convolution_0_to_5": ordinary,
        "m1_required_components_0_to_5": required,
        "dependencies": {
            "b1_certificate": b1_dependency,
            "b2_certificate_path": b2_path.name,
            "b2_certificate_sha256": hashlib.sha256(
                b2_path.read_bytes()
            ).hexdigest(),
        },
        "source_sha256": hashlib.sha256(
            pathlib.Path(__file__).read_bytes()
        ).hexdigest(),
        "solutions": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate")
    parser.add_argument("--summary-only", action="store_true")
    parser.add_argument("--query", nargs=3,
                        metavar=("MODE", "HOLES", "COMPONENTS"))
    args = parser.parse_args()
    if args.query:
        mode, holes, components = args.query
        result = exists_three(
            DefectCapacityModel(), mode, int(holes), int(components)
        )
        print(json.dumps(result, indent=2, sort_keys=True))
        return 0
    result = run_audit()
    if args.certificate:
        pathlib.Path(args.certificate).write_text(
            json.dumps(result, indent=2, sort_keys=True) + "\n"
        )
    if not args.summary_only:
        print(json.dumps(result, indent=2, sort_keys=True))
    print(
        "M1_THREE_DEFECT_PHASE_OK",
        "queries", len(result["three_gap_one_trail_queries"]),
        "nodes", sum(row["nodes"] for row in
                     result["three_gap_one_trail_queries"]),
        "ordinary4",
        result["four_trail_ordinary_convolution_0_to_5"],
        "required", result["m1_required_components_0_to_5"],
        "solutions", result["solutions"],
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
