#!/usr/bin/env python3
"""Independent string verifier for the complete m=3 forest-row certificate."""

from __future__ import annotations

import argparse
import collections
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


COMPONENT_BOUND = (
    4, 5, 7, 8, 10, 11, 12, 13,
    14, 15, 16, 17, 19, 20, 22, 23,
)
EXPECTED_COUNTS = (
    1, 0, 1, 0, 1, 0, 0, 2,
    2, 20, 28, 10, 4, 0, 2, 0,
)
ALL_CLASSES = (1 << 120) - 1


def popcount(value):
    return bin(value).count("1")


class StringModel:
    def __init__(self):
        raw = instance()
        self.by_label_length = {}
        self.identity = {}
        self.by_start_length = {}
        for alpha, group in raw.items():
            for block, start, length, row_alpha, beta, classes in group:
                assert alpha == row_alpha
                row = (
                    block, start, length, alpha, beta,
                    sum(1 << value for value in classes),
                )
                self.by_label_length.setdefault((alpha, length), []).append(row)
                key = (start, length)
                assert key not in self.by_start_length
                self.by_start_length[key] = row
                if start == IDENTITY:
                    assert length not in self.identity
                    self.identity[length] = row
        assert len(self.by_start_length) == 3600

    def enumerate(self, rows, total_length):
        paths = []
        failed = set()

        def visit(label, classes, blocks, left, length_left, path):
            if left == 0:
                if length_left == 0:
                    paths.append(path)
                    return True
                return False
            if (length_left < left or length_left > 5 * left
                    or length_left > 120 - popcount(classes)):
                return False
            key = (label, classes, blocks, left, length_left)
            if key in failed:
                return False
            found = False
            low = max(1, length_left - 5 * (left - 1))
            high = min(5, length_left - (left - 1))
            for length in range(high, low - 1, -1):
                for row in self.by_label_length[label, length]:
                    block_bit = 1 << row[0]
                    if classes & row[5] or blocks & block_bit:
                        continue
                    if visit(
                            row[4], classes | row[5], blocks | block_bit,
                            left - 1, length_left - length,
                            path + (row,)):
                        found = True
            if not found:
                failed.add(key)
            return found

        low = max(1, total_length - 5 * (rows - 1))
        high = min(5, total_length - (rows - 1))
        for length in range(high, low - 1, -1):
            row = self.identity[length]
            visit(
                row[4], row[5], 1 << row[0], rows - 1,
                total_length - length, (row,),
            )
        return tuple(paths)

    @staticmethod
    def masks(path):
        classes = 0
        blocks = 0
        for row in path:
            assert not classes & row[5]
            assert not blocks & (1 << row[0])
            classes |= row[5]
            blocks |= 1 << row[0]
        return classes, blocks

    def images(self, path):
        result = {}
        for labels in itertools.permutations("012345"):
            translation = str.maketrans("012345", "".join(labels))
            image = tuple(
                self.by_start_length[(row[1].translate(translation), row[2])]
                for row in path
            )
            result[image] = self.masks(image) + (image,)
        assert len(result) == 720
        return tuple(result.values())


def reconstruct_block_masks():
    permutations = tuple(
        "".join(row) for row in itertools.permutations("012345")
    )
    names = sorted({canonical_rotation(word) for word in permutations})
    class_index = {name: index for index, name in enumerate(names)}
    unseen = set(permutations)
    masks = []
    while unseen:
        state = min(unseen)
        orbit = []
        for _ in range(5):
            orbit.append(state)
            unseen.remove(state)
            state = F(state)
        assert state == orbit[0]
        masks.append(sum(
            1 << class_index[canonical_rotation(word)] for word in orbit
        ))
    assert len(masks) == 144
    return tuple(masks)


def independent_cover(block_masks, base_blocks, missing, target):
    candidates = [
        mask & missing for block, mask in enumerate(block_masks)
        if not base_blocks & (1 << block) and mask & missing
    ]
    suffix = [0] * (len(candidates) + 1)
    for position in range(len(candidates) - 1, -1, -1):
        suffix[position] = suffix[position + 1] | candidates[position]

    @functools.lru_cache(maxsize=None)
    def decide(position, chosen, covered):
        if covered == missing:
            return True
        if chosen == target or position == len(candidates):
            return False
        if covered | suffix[position] != missing:
            return False
        if popcount(missing & ~covered) > 5 * (target - chosen):
            return False
        return (
            decide(position + 1, chosen + 1,
                   covered | candidates[position])
            or decide(position + 1, chosen, covered)
        )

    return decide(0, 0, 0), decide.cache_info().misses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate",
        default="frontier_m3_sharp_pair_payload_certificate.json",
    )
    args = parser.parse_args()
    certificate_path = pathlib.Path(args.certificate)
    certificate = json.loads(certificate_path.read_text())
    assert certificate["format"] == (
        "frontier-m3-sharp-pair-payload-certificate-v1"
    )
    assert tuple(certificate["component_bound_0_to_15"]) == COMPONENT_BOUND

    model = StringModel()
    templates = tuple(
        model.enumerate(components, 5 * components - holes)
        for holes, components in enumerate(COMPONENT_BOUND)
    )
    assert tuple(map(len, templates)) == EXPECTED_COUNTS
    assert list(EXPECTED_COUNTS) == certificate[
        "normalized_template_counts_0_to_15"
    ]
    image_cache = {
        path: model.images(path) for paths in templates for path in paths
    }
    block_masks = reconstruct_block_masks()

    expected_pairs = (20160, 51840, 28800, 2880, 2880, 0, 0, 720)
    expected_disjoint = (0, 0, 0, 0, 4, 0, 0, 19)
    independent_states = []
    for r, certificate_row in enumerate(certificate["rows_r0_to_r7"]):
        holes = 15 - r
        components = 27 - r
        pairs = 0
        disjoint = []
        for left_holes in range(holes + 1):
            right_holes = holes - left_holes
            if (COMPONENT_BOUND[left_holes]
                    + COMPONENT_BOUND[right_holes] != components):
                continue
            for first in templates[left_holes]:
                first_classes, first_blocks = model.masks(first)
                for second in templates[right_holes]:
                    for second_classes, second_blocks, _ in image_cache[second]:
                        pairs += 1
                        if (first_classes & second_classes
                                or first_blocks & second_blocks):
                            continue
                        disjoint.append((
                            first_classes | second_classes,
                            first_blocks | second_blocks,
                        ))
        assert pairs == expected_pairs[r] == certificate_row["pair_checks"]
        assert (len(disjoint) == expected_disjoint[r]
                == certificate_row["disjoint_base_pairs"])

        claimed = collections.Counter(
            (row["missing_class_mask_hex"], row["base_block_mask_hex"])
            for row in certificate_row["payload_records"]
        )
        for base_classes, base_blocks in disjoint:
            missing = ALL_CLASSES ^ base_classes
            key = (format(missing, "030x"), format(base_blocks, "036x"))
            claimed[key] -= 1
            found, states = independent_cover(
                block_masks, base_blocks, missing, r
            )
            assert not found
            independent_states.append(states)
        assert all(value == 0 for value in claimed.values())
        assert certificate_row["payload_solutions"] == 0

    assert certificate["solutions"] == 0
    print(
        "M3_SHARP_PAIR_PAYLOAD_VERIFY_OK",
        "payload_state_sum", sum(independent_states),
        "certificate_sha256",
        hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
        "verifier_sha256",
        hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
