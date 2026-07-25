#!/usr/bin/env python3
"""Independent string verifier for the m=4,r=6 hidden-block certificate."""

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


SKELETON = (
    5, 5, 5, 3, 5, 5, 3, 5, 5, 2, 5,
    5, 2, 5, 5, 3, 5, 5, 3, 5, 5, 5,
)
ALL_CLASSES = (1 << 120) - 1


def popcount(value):
    return bin(value).count("1")


def normalized_trails(by_alpha, lengths):
    result = []

    def extend(position, path, blocks, classes):
        if position == len(lengths):
            result.append(path)
            return
        for row in by_alpha[path[-1][4]]:
            block, _, length, _, _, covered = row
            if length != lengths[position]:
                continue
            if block in blocks or covered & classes:
                continue
            extend(
                position + 1, path + (row,), blocks | {block},
                classes | covered,
            )

    for row in by_alpha[IDENTITY[:3]]:
        block, start, length, _, _, covered = row
        if start == IDENTITY and length == lengths[0]:
            extend(1, (row,), {block}, covered)
    return tuple(result)


def block_masks():
    permutations = tuple(
        "".join(row) for row in itertools.permutations("012345")
    )
    class_names = sorted({canonical_rotation(word) for word in permutations})
    class_index = {name: index for index, name in enumerate(class_names)}
    unseen = set(permutations)
    result = []
    while unseen:
        state = min(unseen)
        orbit = []
        for _ in range(5):
            orbit.append(state)
            unseen.remove(state)
            state = F(state)
        assert state == orbit[0]
        result.append(sum(
            1 << class_index[canonical_rotation(word)] for word in orbit
        ))
    assert len(result) == 144 and all(popcount(mask) == 5 for mask in result)
    return tuple(result)


def independent_cover(masks, base_blocks, missing):
    candidates = [
        mask & missing for block, mask in enumerate(masks)
        if not base_blocks & (1 << block) and mask & missing
    ]
    suffix = [0] * (len(candidates) + 1)
    for position in range(len(candidates) - 1, -1, -1):
        suffix[position] = suffix[position + 1] | candidates[position]

    @functools.lru_cache(maxsize=None)
    def decide(position, chosen, covered):
        if covered == missing:
            return True
        if chosen == 6 or position == len(candidates):
            return False
        if covered | suffix[position] != missing:
            return False
        if popcount(missing & ~covered) > 5 * (6 - chosen):
            return False
        return (
            decide(position + 1, chosen + 1,
                   covered | candidates[position])
            or decide(position + 1, chosen, covered)
        )

    found = decide(0, 0, 0)
    histogram = collections.Counter(popcount(mask) for mask in candidates)
    return found, len(candidates), {
        str(size): histogram[size] for size in sorted(histogram)
    }, decide.cache_info().misses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate", default="frontier_m4_r6_hidden_block_certificate.json"
    )
    args = parser.parse_args()
    path = pathlib.Path(args.certificate)
    certificate = json.loads(path.read_text())
    assert certificate["format"] == (
        "frontier-m4-r6-hidden-block-certificate-v1"
    )
    assert tuple(certificate["skeleton"]) == SKELETON

    trails = normalized_trails(instance(), SKELETON)
    assert len(trails) == certificate["normalized_base_trails"] == 2
    masks = block_masks()
    claimed = {
        (row["missing_class_mask_hex"], row["base_block_mask_hex"]): row
        for row in certificate["trail_records"]
    }
    cache_states = []
    for trail in trails:
        base_classes = sum(1 << value for row in trail for value in row[5])
        base_blocks = sum(1 << row[0] for row in trail)
        assert popcount(base_classes) == 96 and popcount(base_blocks) == 22
        missing = ALL_CLASSES ^ base_classes
        key = (format(missing, "030x"), format(base_blocks, "036x"))
        record = claimed.pop(key)
        found, count, histogram, states = independent_cover(
            masks, base_blocks, missing
        )
        assert not found
        primary = record["six_hidden_block_cover"]
        assert not primary["found"]
        assert count == primary["candidate_blocks_meeting_missing_classes"]
        assert histogram == primary["candidate_missing_incidence_histogram"]
        cache_states.append(states)
    assert not claimed and certificate["solutions"] == 0

    print(
        "M4_R6_HIDDEN_BLOCK_VERIFY_OK",
        "independent_states", cache_states,
        "certificate_sha256", hashlib.sha256(path.read_bytes()).hexdigest(),
        "verifier_sha256",
        hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
