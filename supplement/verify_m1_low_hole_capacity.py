#!/usr/bin/env python3
"""Independent string verifier for the m=1 low-hole four-trail certificate."""

from __future__ import annotations

import argparse
import functools
import hashlib
import itertools
import json
import pathlib

from verify_reset_phase_lemma import F, IDENTITY, canonical_rotation, instance


EXPECTED_FORMAT = "m1-low-hole-four-trail-capacity-v2"
DEPENDENCY_FORMATS = {
    "ordinary": "reset-phase-capacity-dp-v1",
    "one_mark": "frontier-m2-b1-weighted-phase-certificate-v1",
    "two_marks": "frontier-m2-b2-two-defect-phase-certificate-v1",
    "three_marks": "frontier-m1-three-defect-phase-certificate-v1",
}
DEPENDENCY_SOURCES = {
    "ordinary": "reset_phase_capacity_dp.py",
    "one_mark": "frontier_m2_b1_weighted_phase.py",
    "two_marks": "frontier_m2_b2_two_defect_phase.py",
    "three_marks": "frontier_m1_three_defect_phase.py",
}
GOALS = {
    "single": (1, 0, range(1, 6)),
    "two_singles": (2, 0, range(2, 6)),
    "double": (0, 1, range(2, 6)),
    "three_singles": (3, 0, range(3, 6)),
    "double_single": (1, 1, range(3, 6)),
}
M1_ROWS = (
    (1, 0, 0, 3, 0, 0), (1, 0, 1, 2, 0, 1),
    (1, 0, 2, 1, 0, 2), (1, 0, 3, 0, 0, 3),
    (1, 1, 1, 1, 0, 0), (1, 1, 2, 0, 0, 1),
    (1, 2, 0, 1, 1, 0), (1, 2, 1, 0, 1, 1),
)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compositions(total, parts):
    if parts == 1:
        yield (total,)
    else:
        for last in range(total + 1):
            for prefix in compositions(total - last, parts - 1):
                yield prefix + (last,)


class StringMultiDefectModel:
    """Rebuild interval rows from permutation strings, not primary indices."""

    def __init__(self):
        raw = instance()
        names = sorted({
            canonical_rotation("".join(row))
            for row in itertools.permutations("012345")
        })
        class_index = {name: index for index, name in enumerate(names)}
        self.rows = {kind: {} for kind in ("ordinary", "single", "double")}
        self.initial = {kind: [] for kind in self.rows}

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
                self.add(alpha, ordinary)

                # Genuine hidden gaps are nonempty omissions with a selected
                # phase on both sides.
                for count in range(1, length - 1):
                    for offset in range(1, length - count):
                        retained = ordered[:offset] + ordered[offset + count:]
                        single = (
                            "single", 5 - length + count, length,
                            sum(1 << value for value in retained),
                            block_bit, beta, ((offset, count),), start,
                        )
                        self.add(alpha, single)

                # Two interior omission runs need S-H-S-H-S, uniquely, in
                # the only possible length-five row.
                if length == 5:
                    double = (
                        "double", 2, 5,
                        sum(1 << ordered[index] for index in (0, 2, 4)),
                        block_bit, beta, ((1, 1), (3, 1)), start,
                    )
                    self.add(alpha, double)

        assert all(len(self.rows["ordinary"][a]) == 30 for a in raw)
        assert all(len(self.rows["single"][a]) == 60 for a in raw)
        assert all(len(self.rows["double"][a]) == 6 for a in raw)

    def add(self, alpha, row):
        self.rows[row[0]].setdefault(alpha, []).append(row)
        if row[7] == IDENTITY:
            self.initial[row[0]].append(row)

    @staticmethod
    def next_run(row, run, reset_on_left):
        kind, cost = row[0], row[1]
        if kind != "ordinary":
            return 0, False
        if cost == 0:
            cap = 3 if reset_on_left else 4
            return None if run == cap else (run + 1, reset_on_left)
        if cost == 1:
            return 0, False
        return None if run > 3 else (0, True)

    def exists(self, singles_goal, doubles_goal, holes_goal, target):
        @functools.lru_cache(maxsize=None)
        def extend(label, classes, blocks, singles, doubles, holes,
                   components, run, reset_on_left):
            if (singles == singles_goal and doubles == doubles_goal
                    and holes == holes_goal and components >= target):
                return True
            if (singles > singles_goal or doubles > doubles_goal
                    or holes > holes_goal):
                return False
            singles_left = singles_goal - singles
            doubles_left = doubles_goal - doubles
            marked_left = singles_left + doubles_left
            holes_left = holes_goal - holes
            minimum = singles_left + 2 * doubles_left
            if holes_left < minimum:
                return False
            rows_left = max(target - components, marked_left)
            if (5 * rows_left - holes_left
                    > 120 - bin(classes).count("1")):
                return False
            cap = 3 if reset_on_left else 4
            disruptors = marked_left + holes_left - minimum
            if components + cap - run + 5 * disruptors < target:
                return False

            kinds = ["ordinary"]
            if singles < singles_goal:
                kinds.append("single")
            if doubles < doubles_goal:
                kinds.append("double")
            choices = [row for kind in kinds for row in self.rows[kind][label]]
            # Deliberately different from the primary ordering: descending
            # string and cost, with ordinary rows interspersed by their names.
            choices.sort(key=lambda row: (row[7], row[0], row[1], row[6]),
                         reverse=True)
            for row in choices:
                if holes + row[1] > holes_goal:
                    continue
                if classes & row[3] or blocks & row[4]:
                    continue
                next_run = self.next_run(row, run, reset_on_left)
                if next_run is None:
                    continue
                if extend(
                        row[5], classes | row[3], blocks | row[4],
                        singles + int(row[0] == "single"),
                        doubles + int(row[0] == "double"),
                        holes + row[1], min(target, components + 1),
                        next_run[0], next_run[1]):
                    return True
            return False

        kinds = ["ordinary"]
        if singles_goal:
            kinds.append("single")
        if doubles_goal:
            kinds.append("double")
        initial = [row for kind in kinds for row in self.initial[kind]]
        initial.sort(key=lambda row: (row[7], row[0], row[1], row[6]),
                     reverse=True)
        for row in initial:
            if row[1] > holes_goal:
                continue
            run = self.next_run(row, 0, False)
            if run is None:
                continue
            if extend(
                    row[5], row[3], row[4],
                    int(row[0] == "single"), int(row[0] == "double"),
                    row[1], 1, run[0], run[1]):
                return True, extend.cache_info().misses
        return False, extend.cache_info().misses


def ordinary_capacity(document):
    table = document["weighted_capacity_table"]
    answer = []
    for holes in range(6):
        values = [
            row["capacity"] + row["resets"]
            + holes - row["reset_holes"]
            for row in table if row["reset_holes"] <= holes
        ]
        answer.append(max(values))
    assert answer == document[
        "one_trail_component_upper_by_holes_0_to_20"][:6]
    return answer


def scenario_types(hidden):
    if hidden == 0:
        return [("ordinary",) * 4]
    if hidden == 1:
        return [tuple("single" if index == trail else "ordinary"
                      for index in range(4)) for trail in range(4)]
    if hidden == 2:
        rows = [tuple(("ordinary", "single", "two_singles")[value]
                      for value in split)
                for split in compositions(2, 4)]
        rows += [tuple("double" if index == trail else "ordinary"
                       for index in range(4)) for trail in range(4)]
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


def verify_scenarios(certificate, bound, local):
    rebuilt = []
    for hidden in range(4):
        scenarios = scenario_types(hidden)
        maxima = []
        counts = []
        for holes in range(6):
            best = -1
            count = 0
            for scenario in scenarios:
                for split in compositions(holes, 4):
                    values = [local[scenario[i]][split[i]] for i in range(4)]
                    if any(value < 0 for value in values):
                        continue
                    count += 1
                    best = max(best, sum(values))
            maxima.append(best)
            counts.append(count)
        rebuilt.append((len(scenarios), maxima, counts))
    rows = certificate["represented_hidden_gap_scenarios"]
    assert [row["represented_hidden_gaps"] for row in rows] == list(range(4))
    assert [row["labelled_scenario_count"] for row in rows] == [
        value[0] for value in rebuilt
    ]
    assert [row["maximum_components_by_holes_0_to_5"] for row in rows] == [
        value[1] for value in rebuilt
    ]
    assert [row["feasible_scenario_hole_split_count_by_holes_0_to_5"]
            for row in rows] == [value[2] for value in rebuilt]

    convolution = []
    for holes in range(6):
        splits = list(compositions(holes, 4))
        values = [(sum(bound[x] for x in split), split) for split in splits]
        maximum = max(value for value, _ in values)
        convolution.append((
            len(splits), maximum,
            [list(split) for value, split in values if value == maximum],
        ))
    certified = certificate["four_trail_convolution"]
    assert [row["holes"] for row in certified] == list(range(6))
    assert [row["ordered_hole_split_count"] for row in certified] == [
        row[0] for row in convolution
    ]
    assert [row["maximum_components"] for row in certified] == [
        row[1] for row in convolution
    ] == [16, 17, 19, 20, 22, 23]
    assert [sorted(row["maximizing_ordered_splits"]) for row in certified] == [
        sorted(row[2]) for row in convolution
    ]
    assert sum(row[0] for row in convolution) == 126


def verify_no_triple_omission_row():
    maximum = 0
    for length in range(1, 6):
        for mask in itertools.product((0, 1), repeat=length):
            if not mask[0] or not mask[-1]:
                continue
            runs = sum(mask[i] == 0 and (i == 0 or mask[i - 1] == 1)
                       for i in range(length))
            maximum = max(maximum, runs)
    assert maximum == 2


def dependency_local_capacities(documents, bound):
    local = {"ordinary": list(bound)}
    one = [-1] * 6
    for row in documents["one_mark"]["frontier"]:
        special = row["special_cost"]
        reset_cost = row["ordinary_reset_cost"]
        resets = row["ordinary_reset_count"]
        for holes in range(max(1, special + reset_cost), 6):
            one[holes] = max(
                one[holes], row["maximum_full_rows"] + 1 + resets
                + holes - special - reset_cost,
            )
    local["single"] = one

    for source_mode, mode in (("two", "two_singles"),
                              ("double", "double")):
        values = [-1] * 6
        for row in documents["two_marks"][
                "two_hidden_gap_threshold_audit"][source_mode]:
            if row["holes"] <= 5:
                values[row["holes"]] = row["proved_component_upper"]
        local[mode] = values

    values = {"three_singles": [-1] * 6, "double_single": [-1] * 6}
    names = {"three-single": "three_singles",
             "double-plus-single": "double_single"}
    for row in documents["three_marks"]["three_gap_one_trail_queries"]:
        mode = names[row["mode"]]
        values[mode][row["holes"]] = row["proved_component_upper"]
    local.update(values)
    assert all(local[mode][holes] <= bound[holes]
               for mode in local for holes in range(6)
               if local[mode][holes] >= 0)
    return local


def verify_tuple_arithmetic(certificate, maxima):
    rows = certificate["tuple_arithmetic"]
    assert len(rows) == len(M1_ROWS)
    rebuilt_eliminated = []
    for values, record in zip(M1_ROWS, rows):
        m, a, b, eta, g, h = values
        assert record["tuple"] == {
            "m": m, "a": a, "b": b, "eta": eta, "g": g, "h": h,
        }
        faces = a - 2 * g
        assert faces >= 0 and b == faces + h
        assert record["extra_faces_to_discard"] == faces
        assert record["initial_trail_upper"] == eta + 1
        assert record["within_face_merges"] == h
        assert record["final_trail_upper"] == eta + 1 + b == 4 - a <= 4
        assert record["represented_gap_upper"] == b <= 3
        comparisons = record["comparisons"]
        assert [row["r"] for row in comparisons] == list(range(a, 6))
        for comparison in comparisons:
            r = comparison["r"]
            holes = 5 - r
            components = 25 - r + a
            assert comparison == {
                "r": r,
                "holes": holes,
                "required_components": components,
                "four_trail_component_upper": maxima[holes],
            }
            assert maxima[holes] < 20 + holes <= components
        rebuilt_eliminated.append(record["tuple"])
    assert sum(len(row["comparisons"]) for row in rows) == 42
    assert certificate["eliminated_rows"] == rebuilt_eliminated


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate",
                        default="m1_low_hole_capacity_certificate.json")
    args = parser.parse_args()
    certificate_path = pathlib.Path(args.certificate)
    certificate = json.loads(certificate_path.read_text())
    assert certificate["format"] == EXPECTED_FORMAT
    assert certificate["solutions"] == 0
    source = pathlib.Path("m1_low_hole_capacity.py")
    assert digest(source) == certificate["source_sha256"]

    documents = {}
    for name, record in certificate["dependencies"].items():
        assert record["format"] == DEPENDENCY_FORMATS[name]
        path = pathlib.Path(record["path"])
        assert digest(path) == record["sha256"]
        document = json.loads(path.read_text())
        assert document["format"] == record["format"]
        source_path = pathlib.Path(DEPENDENCY_SOURCES[name])
        assert digest(source_path) == document["source_sha256"]
        documents[name] = document
    assert documents["one_mark"]["solutions"] == 0
    assert documents["two_marks"]["solutions"] == 0

    bound = ordinary_capacity(documents["ordinary"])
    assert certificate["ordinary_one_trail_bound_0_to_5"] == bound
    verify_no_triple_omission_row()

    model = StringMultiDefectModel()
    state_counts = {}
    local = dependency_local_capacities(documents, bound)
    assert certificate["local_component_capacities_by_holes_0_to_5"] == local
    for mode, (singles, doubles, holes_range) in GOALS.items():
        state_counts[mode] = []
        for holes in holes_range:
            target = bound[holes] + 1
            found, states = model.exists(
                singles, doubles, holes, target
            )
            assert not found
            state_counts[mode].append(states)

    verify_scenarios(certificate, bound, local)
    required = certificate[
        "m1_minimum_required_components_by_holes_0_to_5"]
    assert required == [20, 21, 22, 23, 24, 25]
    maxima = [row["maximum_components"]
              for row in certificate["four_trail_convolution"]]
    assert all(maxima[holes] < required[holes] for holes in range(6))
    verify_tuple_arithmetic(certificate, maxima)

    print(
        "M1_LOW_HOLE_CAPACITY_VERIFY_OK",
        "tuples", len(certificate["tuple_arithmetic"]),
        "three_state_sum", sum(state_counts["three_singles"]),
        "double_single_state_sum", sum(state_counts["double_single"]),
        "four_trail", maxima,
        "certificate_sha256", digest(certificate_path),
        "verifier_sha256", digest(pathlib.Path(__file__)),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
