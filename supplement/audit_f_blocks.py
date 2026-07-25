#!/usr/bin/env python3
"""Exhaustive audit of the residual full-F-block cost-3 connector lemma.

This is the finite check used in the r=0, q=24 structural slice.  For every
oriented permutation P=(a,b,c,d,e,z), a full cost-2 block follows the five
starts P,F(P),...,F^4(P).  We enumerate all six cost-3-compatible starts for a
following full block and compare the sets of cost-1 rotation classes covered.
Exactly one target is both outside the old F-block and disjoint from it; it is
G(P)=(b,c,d,a,e,z).  The map G has order four.
"""

import itertools

from exact_path_sat import append_cost


def rotate(p, k=1):
    return p[k:] + p[:k]


def F(p):
    return p[1:5] + p[:1] + p[5:]


def G(p):
    return p[1:4] + p[:1] + p[4:]


def orbit(function, p, length):
    result = []
    for _ in range(length):
        result.append(p)
        p = function(p)
    return result


def rotation_class(p):
    return min(orbit(rotate, p, len(p)))


def block_classes(p):
    return {rotation_class(q) for q in orbit(F, p, 5)}


def main():
    checked_targets = 0
    intersection_histogram = {}
    for p in itertools.permutations(range(1, 7)):
        block = set(orbit(F, p, 5))
        classes = block_classes(p)
        last_start = orbit(F, p, 5)[-1]
        endpoint = rotate(last_start, 5)
        prefix = endpoint[-3:]
        remainder = tuple(sorted(set(p) - set(prefix)))
        disjoint_new = []

        for tail in itertools.permutations(remainder):
            q = prefix + tail
            assert append_cost(endpoint, q) == 3
            overlap = len(classes & block_classes(q))
            intersection_histogram[overlap] = (
                intersection_histogram.get(overlap, 0) + 1)
            if q not in block and overlap == 0:
                disjoint_new.append(q)
            checked_targets += 1

        assert disjoint_new == [G(p)], (p, disjoint_new, G(p))
        assert G(G(G(G(p)))) == p
        assert len({p, G(p), G(G(p)), G(G(G(p)))}) == 4

    assert checked_targets == 720 * 6
    print("oriented blocks checked: 720")
    print("cost-3 targets checked: 4320")
    print("old/new block rotation-class intersection histogram:",
          dict(sorted(intersection_histogram.items())))
    print("unique disjoint new target is G(P); G has order 4: PASS")


if __name__ == "__main__":
    main()
