#!/usr/bin/env python3
"""Arithmetic certificate for the remaining m=1 low-hole frontier rows.

This script combines the independently generated ordinary, one-defect,
two-defect, and three-defect one-trail capacities.  Its only search is the
finite convolution over all labelled hidden-gap and four-trail hole
distributions.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib


DEPENDENCIES = (
    ("ordinary", "reset_phase_capacity_certificate.json",
     "reset-phase-capacity-dp-v1"),
    ("one_mark", "frontier_m2_b1_weighted_phase_certificate.json",
     "frontier-m2-b1-weighted-phase-certificate-v1"),
    ("two_marks", "frontier_m2_b2_two_defect_phase_certificate.json",
     "frontier-m2-b2-two-defect-phase-certificate-v1"),
    ("three_marks", "frontier_m1_three_defect_phase_certificate.json",
     "frontier-m1-three-defect-phase-certificate-v1"),
)

# (m,a,b,eta,g,h), exactly the eight D=4 rows with m=1.
M1_ROWS = (
    (1, 0, 0, 3, 0, 0), (1, 0, 1, 2, 0, 1),
    (1, 0, 2, 1, 0, 2), (1, 0, 3, 0, 0, 3),
    (1, 1, 1, 1, 0, 0), (1, 1, 2, 0, 0, 1),
    (1, 2, 0, 1, 1, 0), (1, 2, 1, 0, 1, 1),
)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(total - first, parts - 1):
            yield (first,) + tail


def dependencies():
    records = {}
    documents = {}
    for name, filename, expected_format in DEPENDENCIES:
        path = pathlib.Path(filename)
        document = json.loads(path.read_text())
        assert document["format"] == expected_format
        assert document.get("solutions", 0) == 0
        records[name] = {
            "path": filename,
            "format": expected_format,
            "sha256": sha256(path),
        }
        documents[name] = document
    return records, documents


def one_mark_capacity(certificate):
    frontier = {
        (row["special_cost"], row["ordinary_reset_cost"],
         row["ordinary_reset_count"]): row["maximum_full_rows"]
        for row in certificate["frontier"]
    }
    answer = [-1] * 6
    for holes in range(1, 6):
        for (special, reset_cost, resets), fulls in frontier.items():
            if special + reset_cost <= holes:
                answer[holes] = max(
                    answer[holes],
                    fulls + 1 + resets + holes - special - reset_cost,
                )
    return answer


def local_capacities(bound, documents):
    one = one_mark_capacity(documents["one_mark"])
    assert all(one[holes] <= bound[holes] for holes in range(1, 6))

    b2 = documents["two_marks"]
    two = {"two_singles": [-1] * 6, "double": [-1] * 6}
    for source_mode, local_mode in (("two", "two_singles"),
                                    ("double", "double")):
        for row in b2["two_hidden_gap_threshold_audit"][source_mode]:
            holes = row["holes"]
            if holes <= 5:
                two[local_mode][holes] = row["proved_component_upper"]
                assert two[local_mode][holes] <= bound[holes]

    b3 = documents["three_marks"]
    three = {"three_singles": [-1] * 6, "double_single": [-1] * 6}
    name = {
        "three-single": "three_singles",
        "double-plus-single": "double_single",
    }
    for row in b3["three_gap_one_trail_queries"]:
        holes = row["holes"]
        mode = name[row["mode"]]
        assert row["excluded_components"] == bound[holes] + 1
        assert row["proved_component_upper"] == bound[holes]
        three[mode][holes] = row["proved_component_upper"]

    return {
        "ordinary": list(bound),
        "single": one,
        "two_singles": two["two_singles"],
        "double": two["double"],
        "three_singles": three["three_singles"],
        "double_single": three["double_single"],
    }


def scenario_types(hidden):
    """Every marked-row distribution on four labelled trails."""

    if hidden == 0:
        return [("ordinary",) * 4]
    if hidden == 1:
        return [tuple("single" if i == trail else "ordinary"
                      for i in range(4)) for trail in range(4)]
    if hidden == 2:
        rows = [tuple(("ordinary", "single", "two_singles")[value]
                      for value in split)
                for split in compositions(2, 4)]
        rows.extend(tuple("double" if i == trail else "ordinary"
                          for i in range(4)) for trail in range(4))
        return rows
    if hidden == 3:
        rows = [tuple(
            ("ordinary", "single", "two_singles", "three_singles")[value]
            for value in split) for split in compositions(3, 4)]
        for double_trail in range(4):
            for single_trail in range(4):
                row = ["ordinary"] * 4
                row[double_trail] = "double"
                row[single_trail] = (
                    "double_single" if single_trail == double_trail
                    else "single"
                )
                rows.append(tuple(row))
        return rows
    raise ValueError(hidden)


def scenario_audit(local):
    rows = []
    for hidden in range(4):
        scenarios = scenario_types(hidden)
        maxima = []
        feasible_counts = []
        for holes in range(6):
            best = -1
            feasible = 0
            for scenario in scenarios:
                for split in compositions(holes, 4):
                    values = [local[scenario[i]][split[i]] for i in range(4)]
                    if any(value < 0 for value in values):
                        continue
                    feasible += 1
                    best = max(best, sum(values))
            maxima.append(best)
            feasible_counts.append(feasible)
        rows.append({
            "represented_hidden_gaps": hidden,
            "labelled_scenario_count": len(scenarios),
            "maximum_components_by_holes_0_to_5": maxima,
            "feasible_scenario_hole_split_count_by_holes_0_to_5": (
                feasible_counts
            ),
        })
    return rows


def four_trail_convolution(bound):
    rows = []
    for holes in range(6):
        splits = list(compositions(holes, 4))
        values = [(sum(bound[value] for value in split), split)
                  for split in splits]
        maximum = max(value for value, _ in values)
        rows.append({
            "holes": holes,
            "ordered_hole_split_count": len(splits),
            "maximum_components": maximum,
            "maximizing_ordered_splits": [
                list(split) for value, split in values if value == maximum
            ],
        })
    assert [row["maximum_components"] for row in rows] == [
        16, 17, 19, 20, 22, 23,
    ]
    assert sum(row["ordered_hole_split_count"] for row in rows) == 126
    return rows


def tuple_arithmetic(convolution):
    records = []
    for m, a, b, eta, g, h in M1_ROWS:
        assert m == 1 and m + a + b + eta == 4
        extra_faces = a - 2 * g
        assert extra_faces >= 0 and b == extra_faces + h
        initial_trails = eta + 1
        final_trails = initial_trails + h + extra_faces
        assert final_trails == eta + 1 + b == 4 - a <= 4
        assert b <= 3
        comparisons = []
        for r in range(a, 6):
            holes = 5 - r
            components = 25 - r + a
            upper = convolution[holes]["maximum_components"]
            assert upper < 20 + holes <= components
            comparisons.append({
                "r": r,
                "holes": holes,
                "required_components": components,
                "four_trail_component_upper": upper,
            })
        records.append({
            "tuple": {
                "m": m, "a": a, "b": b, "eta": eta,
                "g": g, "h": h,
            },
            "extra_faces_to_discard": extra_faces,
            "initial_trail_upper": initial_trails,
            "within_face_merges": h,
            "final_trail_upper": final_trails,
            "represented_gap_upper": b,
            "comparisons": comparisons,
        })
    assert sum(len(row["comparisons"]) for row in records) == 42
    return records


def run_audit():
    records, documents = dependencies()
    bound = documents["ordinary"][
        "one_trail_component_upper_by_holes_0_to_20"][:6]
    assert bound == [4, 5, 7, 8, 10, 11]
    local = local_capacities(bound, documents)
    scenarios = scenario_audit(local)
    convolution = four_trail_convolution(bound)
    minimum_required = [20 + holes for holes in range(6)]
    assert all(convolution[h]["maximum_components"] < minimum_required[h]
               for h in range(6))
    tuples = tuple_arithmetic(convolution)
    return {
        "format": "m1-low-hole-four-trail-capacity-v2",
        "dependencies": records,
        "ordinary_one_trail_bound_0_to_5": bound,
        "local_component_capacities_by_holes_0_to_5": local,
        "represented_hidden_gap_scenarios": scenarios,
        "four_trail_convolution": convolution,
        "m1_minimum_required_components_by_holes_0_to_5": minimum_required,
        "tuple_arithmetic": tuples,
        "eliminated_rows": [row["tuple"] for row in tuples],
        "source_sha256": sha256(pathlib.Path(__file__)),
        "solutions": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate")
    parser.add_argument("--summary-only", action="store_true")
    args = parser.parse_args()
    result = run_audit()
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.certificate:
        pathlib.Path(args.certificate).write_text(rendered)
    if not args.summary_only:
        print(rendered, end="")
    print(
        "M1_LOW_HOLE_CAPACITY_OK",
        "tuples", len(result["tuple_arithmetic"]),
        "scenario_counts", [row["labelled_scenario_count"]
                            for row in result[
                                "represented_hidden_gap_scenarios"]],
        "four_trail", [row["maximum_components"]
                       for row in result["four_trail_convolution"]],
        "solutions", result["solutions"],
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
