#!/usr/bin/env python3
"""Independent string verifier for the m=2,b=2 two-defect certificate."""

from __future__ import annotations

import argparse
import functools
import hashlib
import itertools
import json
import pathlib

from verify_reset_phase_lemma import (
    F,
    IDENTITY,
    canonical_rotation,
    instance,
)


ORDINARY = (4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16)
THRESHOLD = {2: 6, 3: 8, 4: 9, 5: 11, 6: 12,
             7: 14, 8: 15, 9: 17, 10: 18}


def popcount(value):
    return bin(value).count("1")


class StringDefectModel:
    def __init__(self):
        raw = instance()
        names = sorted({
            canonical_rotation("".join(row))
            for row in itertools.permutations("012345")
        })
        class_index = {name: index for index, name in enumerate(names)}
        self.rows = {kind: {} for kind in ("ordinary", "single", "double")}
        self.initial = {kind: [] for kind in self.rows}
        self.ordinary_by_length = {}
        for alpha, group in raw.items():
            for base in group:
                block, start, length, row_alpha, beta, classes = base
                assert alpha == row_alpha
                state = start
                ordered = []
                for _ in range(length):
                    ordered.append(class_index[canonical_rotation(state)])
                    state = F(state)
                assert set(ordered) == classes
                block_bit = 1 << block
                ordinary = (
                    "ordinary", 5 - length, length,
                    sum(1 << value for value in ordered),
                    block_bit, beta, (), start,
                )
                self.rows["ordinary"].setdefault(alpha, []).append(ordinary)
                self.ordinary_by_length.setdefault((alpha, length), []).append(
                    ordinary
                )
                if start == IDENTITY:
                    self.initial["ordinary"].append(ordinary)

                for omitted in range(1, length - 1):
                    for offset in range(1, length - omitted):
                        retained = ordered[:offset] + ordered[offset + omitted:]
                        special = (
                            "single", 5 - length + omitted, length,
                            sum(1 << value for value in retained),
                            block_bit, beta, ((offset, omitted),), start,
                        )
                        self.rows["single"].setdefault(alpha, []).append(special)
                        if start == IDENTITY:
                            self.initial["single"].append(special)
                if length == 5:
                    special = (
                        "double", 2, 5,
                        sum(1 << ordered[index] for index in (0, 2, 4)),
                        block_bit, beta, ((1, 1), (3, 1)), start,
                    )
                    self.rows["double"].setdefault(alpha, []).append(special)
                    if start == IDENTITY:
                        self.initial["double"].append(special)
        assert all(len(self.rows["ordinary"][alpha]) == 30 for alpha in raw)
        assert all(len(self.rows["single"][alpha]) == 60 for alpha in raw)
        assert all(len(self.rows["double"][alpha]) == 6 for alpha in raw)

    @staticmethod
    def next_run(row, run, reset_on_left):
        kind, cost = row[0], row[1]
        if kind != "ordinary":
            return (0, False)
        if cost == 0:
            cap = 3 if reset_on_left else 4
            return None if run == cap else (run + 1, reset_on_left)
        if cost == 1:
            return (0, False)
        return None if run > 3 else (0, True)

    def ordinary_exists(self, lengths):
        lengths = tuple(lengths)

        def extend(position, label, classes, blocks):
            if position == len(lengths):
                return True
            for row in self.ordinary_by_length[label, lengths[position]]:
                if classes & row[3] or blocks & row[4]:
                    continue
                if extend(
                        position + 1, row[5], classes | row[3],
                        blocks | row[4]):
                    return True
            return False

        for row in self.initial["ordinary"]:
            if row[2] != lengths[0]:
                continue
            if extend(1, row[5], row[3], row[4]):
                return True
        return False

    def exists(self, mode, holes_goal, target):
        goal = 2 if mode == "two" else 1
        kind = "single" if mode == "two" else "double"
        minimum_cost = 1 if mode == "two" else 2

        @functools.lru_cache(maxsize=None)
        def extend(label, classes, blocks, marked, holes, components,
                   full_run, reset_on_left):
            if marked == goal and holes == holes_goal and components >= target:
                return True
            if marked > goal or holes > holes_goal:
                return False
            marked_left = goal - marked
            holes_left = holes_goal - holes
            required_cost = marked_left * minimum_cost
            if holes_left < required_cost:
                return False
            rows_needed = max(target - components, marked_left)
            if 5 * rows_needed - holes_left > 120 - popcount(classes):
                return False
            current_cap = 3 if reset_on_left else 4
            disruptors = marked_left + holes_left - required_cost
            if (components + current_cap - full_run + 5 * disruptors
                    < target):
                return False

            choices = list(self.rows["ordinary"][label])
            if marked < goal:
                choices.extend(self.rows[kind][label])
            # A different deterministic order from the primary search.
            choices.sort(key=lambda row: (
                row[0], -row[1], row[7], row[6]
            ))
            for row in choices:
                if holes + row[1] > holes_goal:
                    continue
                if classes & row[3] or blocks & row[4]:
                    continue
                run = self.next_run(row, full_run, reset_on_left)
                if run is None:
                    continue
                if extend(
                        row[5], classes | row[3], blocks | row[4],
                        marked + int(row[0] == kind), holes + row[1],
                        min(target, components + 1), run[0], run[1]):
                    return True
            return False

        initial = list(self.initial["ordinary"]) + list(self.initial[kind])
        initial.sort(key=lambda row: (row[0], -row[1], row[7], row[6]))
        for row in initial:
            if row[1] > holes_goal:
                continue
            run = self.next_run(row, 0, False)
            if run is None:
                continue
            if extend(
                    row[5], row[3], row[4], int(row[0] == kind), row[1],
                    1, run[0], run[1]):
                return True, extend.cache_info().misses
        return False, extend.cache_info().misses


def pair_bound(holes):
    return max(ORDINARY[left] + ORDINARY[holes - left]
               for left in range(holes + 1))


def audit_coarsening_orders():
    """Independently exhaust the initial 3 and 2+2 cyclic chain orders."""

    arrangements = 0
    safe_moves = 0
    for groups in (((0, 1, 2),), ((0, 1), (2, 3))):
        edges = tuple(edge for group in groups for edge in group)
        for order in itertools.permutations(edges):
            position = {edge: index for index, edge in enumerate(order)}
            safe = [
                (group_index, left, group[(index + 1) % len(group)])
                for group_index, group in enumerate(groups)
                for index, left in enumerate(group)
                if position[left] < position[group[(index + 1) % len(group)]]
            ]
            assert safe
            arrangements += 1
            safe_moves += len(safe)
    return arrangements, safe_moves


def recompute_arithmetic(b1):
    frontier = {
        (row["special_cost"], row["ordinary_reset_cost"],
         row["ordinary_reset_count"]): row["maximum_full_rows"]
        for row in b1["frontier"]
    }
    one = [-1] * 11
    one_keys = [[] for _ in range(11)]
    for holes in range(11):
        for key, fulls in frontier.items():
            cost, reset_cost, resets = key
            if cost + reset_cost <= holes:
                value = fulls + 1 + resets + holes - cost - reset_cost
                if value > one[holes]:
                    one[holes] = value
                    one_keys[holes] = [key]
                elif value == one[holes]:
                    one_keys[holes].append(key)
    result = []
    for r in range(11):
        holes = 10 - r
        required = 26 - r
        separate = -1
        separate_splits = []
        for left in range(1, holes):
            for right in range(1, holes - left + 1):
                split = (left, right, holes - left - right)
                value = one[left] + one[right] + ORDINARY[split[2]]
                if value > separate:
                    separate = value
                    separate_splits = [split]
                elif value == separate:
                    separate_splits.append(split)
        same = -1
        same_splits = []
        for marked in range(2, holes + 1):
            split = (marked, holes - marked)
            value = THRESHOLD[marked] - 1 + pair_bound(split[1])
            if value > same:
                same = value
                same_splits = [split]
            elif value == same:
                same_splits.append(split)
        assert separate <= required and same < required
        result.append((separate, same, separate_splits, same_splits))
    return result, one_keys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate",
        default="frontier_m2_b2_two_defect_phase_certificate.json",
    )
    args = parser.parse_args()
    certificate_path = pathlib.Path(args.certificate)
    certificate = json.loads(certificate_path.read_text())
    assert certificate["format"] == (
        "frontier-m2-b2-two-defect-phase-certificate-v1"
    )
    assert certificate["solutions"] == 0
    assert tuple(certificate["ordinary_component_bound_0_to_10"]) == ORDINARY
    primary_path = pathlib.Path("frontier_m2_b2_two_defect_phase.py")
    assert hashlib.sha256(primary_path.read_bytes()).hexdigest() == (
        certificate["source_sha256"]
    )

    arrangements, safe_moves = audit_coarsening_orders()
    coarsening = certificate["coarsening_audit"]
    assert arrangements == coarsening["initial_relative_orders"] == 30
    assert safe_moves == coarsening["safe_first_moves"] == 57
    assert coarsening["merges"] == 2
    assert coarsening["initial_trails"] == 1
    assert coarsening["maximum_final_trails"] == 3
    assert coarsening["second_merge_covered_by_general_cyclic_order_audit"]

    model = StringDefectModel()
    assert model.ordinary_exists((5, 5, 5, 5))
    assert not model.ordinary_exists((5, 5, 5, 5, 5))
    for reset in (1, 2, 3):
        assert not model.ordinary_exists((5, 5, 5, 5, reset))
        assert not model.ordinary_exists((reset, 5, 5, 5, 5))

    states = {"two": [], "double": []}
    for holes, target in THRESHOLD.items():
        for mode in states:
            found, count = model.exists(mode, holes, target)
            assert not found
            states[mode].append(count)
    assert set(certificate["two_hidden_gap_threshold_audit"]) == set(states)
    for mode, rows in certificate["two_hidden_gap_threshold_audit"].items():
        assert [row["holes"] for row in rows] == list(THRESHOLD)
        assert [row["excluded_component_threshold"] for row in rows] == list(
            THRESHOLD.values()
        )

    b1_path = pathlib.Path(
        certificate["b1_certificate_dependency"]["path"]
    )
    assert hashlib.sha256(b1_path.read_bytes()).hexdigest() == (
        certificate["b1_certificate_dependency"]["sha256"]
    )
    b1 = json.loads(b1_path.read_text())
    assert b1["format"] == "frontier-m2-b1-weighted-phase-certificate-v1"
    assert b1["solutions"] == 0
    arithmetic, one_keys = recompute_arithmetic(b1)
    assert [row["two_rows_separate_trails_bound"]
            for row in certificate["global_bounds"]] == [
                row[0] for row in arithmetic
            ]
    assert [row["two_rows_same_trail_bound"]
            for row in certificate["global_bounds"]] == [
                row[1] for row in arithmetic
            ]
    assert [row["two_rows_separate_trails_maximizing_splits"]
            for row in certificate["global_bounds"]] == [
                [list(split) for split in row[2]] for row in arithmetic
            ]
    assert [row["two_rows_same_trail_maximizing_splits"]
            for row in certificate["global_bounds"]] == [
                [list(split) for split in row[3]] for row in arithmetic
            ]
    sharp = {
        tuple(row["key"]): row
        for row in b1["sharp_endpoint_audit"]["cases"]
    }
    endpoint_keys = {(1, 2, 1), (1, 4, 2)}
    for key in endpoint_keys:
        assert all(
            row["omitted_start"] in (0, 4)
            for row in sharp[key]["omission_offsets"]
        )
    equality_splits = arithmetic[0][2]
    assert equality_splits == [
        (3, 3, 4), (3, 5, 2), (5, 3, 2), (5, 5, 0)
    ]
    for left, right, _ in equality_splits:
        assert one_keys[left] and one_keys[right]
        assert set(one_keys[left] + one_keys[right]) <= endpoint_keys

    b1_bounds = {row["r"]: row for row in b1["global_bounds"]}
    reductions = certificate["zero_and_one_hidden_gap_reductions"]
    assert [row["r"] for row in reductions] == list(range(11))
    for row in reductions:
        r = row["r"]
        effective = 9 - r
        absent_bound = 12 + (3 * effective) // 2 if effective >= 0 else -1
        assert row["absent_hole_component_bound"] == absent_bound < 26 - r
        assert row["b1_defective_row_bound"] == b1_bounds[r][
            "defective_row_component_bound"
        ]
        assert row["b1_status"] == b1_bounds[r]["status"]

    print(
        "M2_B2_TWO_DEFECT_PHASE_VERIFY_OK",
        "two_state_sum", sum(states["two"]),
        "double_state_sum", sum(states["double"]),
        "certificate_sha256",
        hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
        "verifier_sha256",
        hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
