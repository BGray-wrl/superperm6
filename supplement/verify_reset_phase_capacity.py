#!/usr/bin/env python3
"""Independent string-model verifier for reset_phase_capacity_certificate.json.

This verifier reconstructs the 3,600 interval rows directly from permutation
strings.  It does not import the integer-indexed candidate generator or the
capacity search that produced the certificate.
"""

from __future__ import annotations

import argparse
import functools
import hashlib
import itertools
import json
import pathlib

from verify_reset_phase_lemma import IDENTITY, instance


class StringCapacitySearch:
    def __init__(self):
        raw = instance()
        self.rows = []
        self.by_label_length = {}
        self.identity = {}
        for alpha, group in raw.items():
            for block, start, length, row_alpha, beta, classes in group:
                assert alpha == row_alpha == start[:3]
                class_mask = sum(1 << value for value in classes)
                row = (block, start, length, beta, class_mask)
                self.rows.append(row)
                self.by_label_length.setdefault((alpha, length), []).append(row)
                if start == IDENTITY:
                    assert length not in self.identity
                    self.identity[length] = row
        assert len(self.rows) == 3600
        assert set(self.identity) == {1, 2, 3, 4, 5}
        assert all(
            len(self.by_label_length[label, length]) == 6
            for label in raw for length in range(1, 6)
        )

    def exists(self, reset_goal, full_goal, holes_goal=None):
        """Decide existence after independently normalizing the first start."""

        if holes_goal is not None and not (
                2 * reset_goal <= holes_goal <= 4 * reset_goal):
            return False
        run_cap = 4 if reset_goal == 0 else 3

        @functools.lru_cache(maxsize=None)
        def extend(label, class_mask, block_mask, resets, holes, fulls,
                   current_run):
            if (resets == reset_goal
                    and (holes_goal is None or holes == holes_goal)
                    and fulls >= full_goal):
                return True
            resets_left = reset_goal - resets
            if resets_left < 0:
                return False
            if holes_goal is None:
                reset_classes_left = resets_left
            else:
                holes_left = holes_goal - holes
                if not 2 * resets_left <= holes_left <= 4 * resets_left:
                    return False
                reset_classes_left = 5 * resets_left - holes_left

            full_slots = run_cap - current_run + run_cap * resets_left
            unused_classes = 120 - bin(class_mask).count("1")
            full_slots = min(
                full_slots,
                (unused_classes - reset_classes_left) // 5,
            )
            if fulls + full_slots < full_goal:
                return False

            if current_run < run_cap:
                for block, _, _, beta, classes in self.by_label_length[
                        label, 5]:
                    block_bit = 1 << block
                    if class_mask & classes or block_mask & block_bit:
                        continue
                    if extend(
                            beta, class_mask | classes,
                            block_mask | block_bit, resets, holes,
                            fulls + 1, current_run + 1):
                        return True

            if resets < reset_goal:
                for length in (1, 2, 3):
                    new_holes = holes + 5 - length
                    if holes_goal is not None and new_holes > holes_goal:
                        continue
                    for block, _, _, beta, classes in self.by_label_length[
                            label, length]:
                        block_bit = 1 << block
                        if class_mask & classes or block_mask & block_bit:
                            continue
                        if extend(
                                beta, class_mask | classes,
                                block_mask | block_bit, resets + 1,
                                new_holes, fulls, 0):
                            return True
            return False

        for length in (5, 3, 2, 1):
            block, _, _, beta, classes = self.identity[length]
            reset = int(length != 5)
            holes = 0 if length == 5 else 5 - length
            full = int(length == 5)
            if extend(
                    beta, classes, 1 << block, reset, holes,
                    full, full):
                return True
        return False

    def normalized_count(self, lengths):
        lengths = tuple(lengths)
        if not lengths:
            return 0

        @functools.lru_cache(maxsize=None)
        def extend(position, label, class_mask, block_mask):
            if position == len(lengths):
                return 1
            total = 0
            for block, _, _, beta, classes in self.by_label_length[
                    label, lengths[position]]:
                block_bit = 1 << block
                if class_mask & classes or block_mask & block_bit:
                    continue
                total += extend(
                    position + 1, beta, class_mask | classes,
                    block_mask | block_bit,
                )
            return total

        block, _, _, beta, classes = self.identity[lengths[0]]
        return extend(1, beta, classes, 1 << block)


def exact_tables(search, certificate):
    general = {
        row["resets"]: row["capacity"]
        for row in certificate["exact_general_capacities"]
    }
    assert set(general) == set(range(9))
    for resets, capacity in general.items():
        assert search.exists(resets, capacity)
        assert not search.exists(resets, capacity + 1)

    weighted = {
        (row["resets"], row["reset_holes"]): row["capacity"]
        for row in certificate["weighted_capacity_table"]
    }
    expected = {(0, 0)}
    expected.update(
        (resets, holes)
        for resets in range(1, 8)
        for holes in range(2 * resets, min(4 * resets, 20) + 1)
    )
    expected.update((8, holes) for holes in range(16, 21))
    expected.update((9, holes) for holes in range(18, 21))
    expected.add((10, 20))
    assert set(weighted) == expected
    for (resets, holes), capacity in sorted(weighted.items()):
        assert search.exists(resets, capacity, holes)
        assert not search.exists(resets, capacity + 1, holes)
    return general, weighted


def component_table(weighted):
    bounds = []
    maximizers = []
    for total_holes in range(21):
        choices = [
            (capacity + resets + total_holes - reset_holes,
             resets, reset_holes, capacity)
            for (resets, reset_holes), capacity in weighted.items()
            if reset_holes <= total_holes
        ]
        best = max(row[0] for row in choices)
        bounds.append(best)
        maximizers.append({
            "exact": [
                {
                    "resets": resets,
                    "reset_holes": reset_holes,
                    "full_capacity": capacity,
                    "loops": total_holes - reset_holes,
                }
                for value, resets, reset_holes, capacity in choices
                if value == best
            ],
        })
    return bounds, maximizers


def template_audit(search):
    segment_vectors = [
        row for row in itertools.product(range(4), repeat=7)
        if sum(row) == 16
    ]
    reset_vectors = [
        row for row in itertools.product((1, 2, 3), repeat=6)
        if sum(5 - length for length in row) == 14
    ]
    hits = []
    for segments in segment_vectors:
        for resets in reset_vectors:
            lengths = []
            for full_count, reset_length in zip(segments, resets):
                lengths.extend([5] * full_count)
                lengths.append(reset_length)
            lengths.extend([5] * segments[-1])
            count = search.normalized_count(lengths)
            if count:
                hits.append({
                    "full_segments": list(segments),
                    "reset_lengths": list(resets),
                    "lengths": lengths,
                    "normalized_trails": count,
                })
    assert len(hits) == 1
    base = tuple(hits[0]["lengths"])
    gaps = [
        search.normalized_count(base[:gap] + (4,) + base[gap:])
        for gap in range(len(base) + 1)
    ]
    return {
        "maximizing_skeletons": hits,
        "loop_gap_counts": gaps,
        "compatible_one_loop_insertions": sum(gaps),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate", default="reset_phase_capacity_certificate.json"
    )
    args = parser.parse_args()
    path = pathlib.Path(args.certificate)
    certificate = json.loads(path.read_text())
    assert certificate["format"] == "reset-phase-capacity-dp-v1"

    search = StringCapacitySearch()
    assert search.normalized_count((5, 5, 5, 5)) > 0
    assert search.normalized_count((5, 5, 5, 5, 5)) == 0
    for reset_length in (1, 2, 3):
        assert search.normalized_count(
            (5, 5, 5, 5, reset_length)
        ) == 0
        assert search.normalized_count(
            (reset_length, 5, 5, 5, 5)
        ) == 0
    _, weighted = exact_tables(search, certificate)
    bounds, maximizers = component_table(weighted)
    assert bounds == certificate[
        "one_trail_component_upper_by_holes_0_to_20"
    ]
    assert maximizers == certificate["one_trail_maximizers"]
    audited_template = template_audit(search)
    assert audited_template == certificate["maximizing_template_audit"]
    killed = [
        row["r"] for row in certificate["frontier_arithmetic"]["m4"]
        if row["eliminated"]
    ]
    assert killed == [
        0, 1, 2, 3, 4, 5,
        7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    ]

    print(
        "RESET_PHASE_CAPACITY_VERIFY_OK",
        "certificate_sha256", hashlib.sha256(path.read_bytes()).hexdigest(),
        "verifier_sha256",
        hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
