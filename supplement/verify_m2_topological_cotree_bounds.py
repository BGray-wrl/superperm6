#!/usr/bin/env python3
"""Compose certified phase bounds for the two topological m=2 rows.

The mathematical input is the seam-free face-representative reduction.  With
h=0 every original T face supplies one chain.  Keeping one face per quotient
component discards c(T)-k=a-2g macroedges, so the original single trail becomes
at most 1+a-2g subtrails and at most a-2g face gaps are hidden.
"""

from __future__ import annotations

import hashlib
import json
import pathlib


HERE = pathlib.Path(__file__).resolve().parent
RESET_SHA256 = (
    "7d91396dce6cc659c6df400be5a6c0427247e18591a7b241a85b3e183a85771d"
)
B1_SHA256 = (
    "a3c1dac92b65b14574170cf85bc98b6dd2737909165040d957cdc89cdcbc2c6a"
)
B2_SHA256 = (
    "ce216974ee5646ae6392f2ae44c543176da6b82740caee2655e30501b5a967e2"
)
B = (4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20,
     22, 23, 24, 25, 26, 27, 28)
D3 = (-1, 12, 13, 16, 17, 19, 20, 22, 23, 25, 26)


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def convolution(trails, holes):
    """Maximum sum of B over an ordered holes composition."""

    values = [0] + [-1] * holes
    for _ in range(trails):
        values = [
            max(values[used] + B[total - used]
                for used in range(total + 1))
            for total in range(holes + 1)
        ]
    return values[holes]


def main():
    reset_path = HERE / "reset_phase_capacity_certificate.json"
    reset = json.loads(reset_path.read_text())
    assert sha256(reset_path) == RESET_SHA256
    assert reset["format"] == "reset-phase-capacity-dp-v1"
    assert tuple(
        reset["one_trail_component_upper_by_holes_0_to_20"]
    ) == B

    b1_path = HERE / "frontier_m2_b1_weighted_phase_certificate.json"
    b1 = json.loads(b1_path.read_text())
    assert sha256(b1_path) == B1_SHA256
    assert b1["format"] == (
        "frontier-m2-b1-weighted-phase-certificate-v1"
    )
    assert b1["solutions"] == 0
    b1_by_holes = {
        row["holes"]: row["defective_row_component_bound"]
        for row in b1["global_bounds"]
    }
    assert tuple(b1_by_holes[u] for u in range(11)) == D3

    b2_path = HERE / "frontier_m2_b2_two_defect_phase_certificate.json"
    b2 = json.loads(b2_path.read_text())
    assert sha256(b2_path) == B2_SHA256
    assert b2["format"] == (
        "frontier-m2-b2-two-defect-phase-certificate-v1"
    )
    assert b2["solutions"] == 0
    assert b2["b1_certificate_dependency"]["sha256"] == B1_SHA256
    b2_by_holes = {}
    for row in b2["global_bounds"]:
        b2_by_holes[row["holes"]] = max(
            row["two_rows_separate_trails_bound"],
            row["two_rows_same_trail_bound"],
            row["one_double_row_bound"],
        )

    c2 = tuple(convolution(2, holes) for holes in range(11))
    c3 = tuple(convolution(3, holes) for holes in range(11))
    assert c2 == (8, 9, 11, 12, 14, 15, 17, 18, 20, 21, 22)
    assert c3 == (12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27)

    profiles = (
        # a=1,g=0: c(T)-k=1.  Discard its surplus face row.  If that
        # face's sole gap is a same-block hole run, the retained row has
        # at most one omission; otherwise it is honest/absent.
        {"name": "a1_g0", "a": 1, "g": 0, "low_r": 1,
         "expected_trails": 2, "expected_hidden": 1},
        # a=2,g=1: c(T)=k already, so there is exactly one original face
        # per component.  No row is discarded and every row is honest.
        {"name": "a2_g1", "a": 2, "g": 1, "low_r": 2,
         "expected_trails": 1, "expected_hidden": 0},
    )

    records = []
    for profile in profiles:
        a = profile["a"]
        hidden = a - 2 * profile["g"]  # c(T)-k
        trails = 1 + hidden             # deleting d edges gives <=d+1 paths
        assert hidden == profile["expected_hidden"]
        assert trails == profile["expected_trails"]
        assert trails <= 3 and hidden <= 1

        for r in range(profile["low_r"], 11):
            holes = 10 - r
            required = 26 - r + a
            assert required == 16 + a + holes

            if hidden == 1:
                # The exact b=1 checker permits three trails and one
                # arbitrary contiguous omission, hence contains this
                # two-subtrail representative model as a subcase.
                direct_bound = D3[holes]
                honest_bound = c2[holes]
            else:
                # No surplus face is removed: one honest row per component
                # remains on the original trail.
                direct_bound = B[holes]
                honest_bound = B[holes]
            assert direct_bound < required
            assert honest_bound < required

            # Conservative cross-check: even allowing three trails and two
            # represented hidden gaps remains strict throughout these ranges.
            assert c3[holes] < required
            assert b2_by_holes[holes] < required
            records.append({
                "profile": profile["name"],
                "r": r,
                "holes": holes,
                "required": required,
                "trails": trails,
                "hidden_gaps": hidden,
                "direct_bound": direct_bound,
                "honest_bound": honest_bound,
                "two_defect_crosscheck": b2_by_holes[holes],
            })

    print(
        "M2_TOPOLOGICAL_COTREE_BOUNDS_VERIFY_OK",
        "rows", len(records),
        "structural_allowances", [(row["name"], row["expected_trails"],
                                    row["expected_hidden"])
                                   for row in profiles],
        "reset_certificate_sha256", sha256(reset_path),
        "b1_certificate_sha256", sha256(b1_path),
        "b2_certificate_sha256", sha256(b2_path),
        "verifier_sha256", sha256(pathlib.Path(__file__)),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
