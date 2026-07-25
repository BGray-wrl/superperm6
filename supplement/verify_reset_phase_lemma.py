#!/usr/bin/env python3
"""Exhaust the finite phase table used by low_defect_reset_lemma.md."""

from __future__ import annotations

import itertools


def rotate(word: str, amount: int = 1) -> str:
    return word[amount:] + word[:amount]


def F(word: str) -> str:
    return word[1:5] + word[0] + word[5]


def canonical_rotation(word: str) -> str:
    return min(rotate(word, amount) for amount in range(6))


def instance():
    permutations = ["".join(p) for p in itertools.permutations("012345")]
    class_names = sorted({canonical_rotation(p) for p in permutations})
    class_index = {name: i for i, name in enumerate(class_names)}

    unseen = set(permutations)
    orbits = []
    while unseen:
        start = min(unseen)
        orbit = []
        state = start
        for _ in range(5):
            orbit.append(state)
            unseen.remove(state)
            state = F(state)
        assert state == start
        orbits.append(tuple(orbit))

    by_alpha = {}
    for block, orbit in enumerate(orbits):
        for phase in range(5):
            for length in range(1, 6):
                states = tuple(orbit[(phase + step) % 5] for step in range(length))
                alpha = states[0][:3]
                endpoint = rotate(states[-1], 5)
                beta = endpoint[-3:]
                classes = frozenset(class_index[canonical_rotation(p)] for p in states)
                assert len(classes) == length
                row = (block, states[0], length, alpha, beta, classes)
                by_alpha.setdefault(alpha, []).append(row)
    return by_alpha


BY_ALPHA = instance()
IDENTITY = "012345"


def witness(lengths):
    """Return a class-disjoint compatible chain sequence, or None."""

    def search(path, used_blocks, used_classes):
        if len(path) == len(lengths):
            return path
        required_length = lengths[len(path)]
        for row in BY_ALPHA.get(path[-1][4], ()):
            block, _, length, _, _, classes = row
            if length != required_length:
                continue
            if block in used_blocks or classes & used_classes:
                continue
            result = search(
                path + (row,), used_blocks | {block}, used_classes | classes
            )
            if result is not None:
                return result
        return None

    for row in BY_ALPHA[IDENTITY[:3]]:
        block, start, length, _, _, classes = row
        if start == IDENTITY and length == lengths[0]:
            result = search((row,), {block}, classes)
            if result is not None:
                return result
    return None


def main():
    # Four full components are possible, but five are not.
    assert witness([5] * 4) is not None
    assert witness([5] * 5) is None

    # A reset is a complementary interval of length 1, 2, or 3.
    for reset in (1, 2, 3):
        assert witness([5] * 3 + [reset]) is not None
        assert witness([reset] + [5] * 3) is not None
        assert witness([5] * 4 + [reset]) is None
        assert witness([reset] + [5] * 4) is None

    # With two resets there are at most eight full components in total.
    # Assertion above limits each of the three full segments to length <= 3,
    # so only the nine-full pattern (3,3,3) still needs exclusion.
    for left in (1, 2, 3):
        for right in (1, 2, 3):
            assert witness([5] * 3 + [left] + [5] * 3 + [right] + [5] * 3) is None

    # The aggregate bounds are sharp for one and two resets.
    sharp_patterns = (
        [5, 5, 5, 3, 5, 5, 5],
        [5, 5, 5, 1, 5, 5, 1, 5, 5, 5],
    )
    for pattern in sharp_patterns:
        assert witness(pattern) is not None

    print("RESET_PHASE_LEMMA_OK")


if __name__ == "__main__":
    main()
