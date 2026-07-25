#!/usr/bin/env python3
"""Enumerate the exact finite profile partition for capped loss at most 149.

For an acyclic cheap-arc cover let p be its number of paths and write

    x1 = 600-r,  x2 = 120+r-q,  x3 = q-p.

Its loss is 120+r+q+p.  The rotation-orbit counting bound gives
r+q >= 24+ceil(r/5).  Together with p>=1, q>=p, and loss<=149 these
conditions leave exactly 115 integer triples.  For UNSAT it is enough to
check the 55 triples of loss exactly 149: every lower-loss triple has at least
149-loss selected cost-three arcs, and deleting that many preserves an
acyclic path cover while increasing loss one unit per deletion.
"""

from __future__ import annotations

import argparse
import json


def profiles():
    result = []
    for r in range(30):
        for q in range(30):
            for paths in range(1, 30):
                if r + q + paths > 29:
                    continue
                if q < paths:
                    continue
                if r + q < 24 + (r + 4) // 5:
                    continue
                histogram = {
                    "none": paths,
                    "cost1": 600 - r,
                    "cost2": 120 + r - q,
                    "cost3": q - paths,
                }
                assert all(value >= 0 for value in histogram.values())
                assert sum(histogram.values()) == 720
                result.append({
                    "r": r,
                    "q": q,
                    "paths": paths,
                    "loss": 120 + r + q + paths,
                    "histogram": histogram,
                })
    assert len(result) == 115
    return result


def frontier_profiles():
    """The loss-149 profiles to which all lower-loss covers can be lifted."""
    result = [profile for profile in profiles() if profile["loss"] == 149]
    assert len(result) == 55
    all_frontier = {
        (profile["r"], profile["q"], profile["paths"])
        for profile in result
    }
    for profile in profiles():
        deficit = 149 - profile["loss"]
        assert profile["histogram"]["cost3"] >= deficit
        lifted = (profile["r"], profile["q"],
                  profile["paths"] + deficit)
        assert lifted in all_frontier
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--all", action="store_true",
                        help="emit all 115 profiles, not just the 55 frontier profiles")
    args = parser.parse_args()
    result = profiles() if args.all else frontier_profiles()
    print(json.dumps(result, indent=None if args.compact else 2,
                     sort_keys=True))


if __name__ == "__main__":
    main()
