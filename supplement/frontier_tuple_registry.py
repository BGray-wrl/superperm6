#!/usr/bin/env python3
"""Live exact-loss-149 profile registry refined by all D=4 tuples."""

from __future__ import annotations

import argparse
import json

from capped3_profile_registry import frontier_profiles


# (m, a, b, eta, g, h), exactly as in the audited D=4 tuple table.
D4_ROWS = (
    (0, 0, 1, 3, 0, 1), (0, 0, 2, 2, 0, 2),
    (0, 0, 3, 1, 0, 3), (0, 0, 4, 0, 0, 4),
    (1, 0, 0, 3, 0, 0), (1, 0, 1, 2, 0, 1),
    (1, 0, 2, 1, 0, 2), (1, 0, 3, 0, 0, 3),
    (1, 1, 1, 1, 0, 0), (1, 1, 2, 0, 0, 1),
    (1, 2, 0, 1, 1, 0), (1, 2, 1, 0, 1, 1),
    (2, 0, 0, 2, 0, 0), (2, 0, 1, 1, 0, 1),
    (2, 0, 2, 0, 0, 2), (2, 1, 1, 0, 0, 0),
    (2, 2, 0, 0, 1, 0),
    (3, 0, 0, 1, 0, 0), (3, 0, 1, 0, 0, 1),
    (4, 0, 0, 0, 0, 0),
)


PROVED_M1_ROWS = {
    (1, 0, 0, 3, 0, 0): "universal four-trail low-hole coarsening",
    (1, 0, 1, 2, 0, 1): "universal four-trail low-hole coarsening",
    (1, 0, 2, 1, 0, 2): "universal four-trail low-hole coarsening",
    (1, 0, 3, 0, 0, 3): "universal four-trail low-hole coarsening",
    (1, 1, 1, 1, 0, 0): "universal four-trail low-hole coarsening",
    (1, 1, 2, 0, 0, 1): "universal four-trail low-hole coarsening",
    (1, 2, 0, 1, 1, 0): "universal four-trail low-hole coarsening",
    (1, 2, 1, 0, 1, 1): "universal four-trail low-hole coarsening",
}

ACTIVE_M1_ROWS = set()


PROVED_M4_WEIGHTED_R = frozenset(
    (*range(0, 6), *range(7, 21))
)


def refinements():
    result = {}
    for row in D4_ROWS:
        m, a, b, eta, g, h = row
        r_values = (0,) if m == 0 else range(a, 5 * m + 1)
        for r in r_values:
            k = 24 + m - r + a
            q = k + b
            paths = eta + 1
            if q < paths or r + q + paths != 29:
                continue
            item = {
                "m": m, "a": a, "b": b, "eta": eta,
                "g": g, "h": h, "r": r, "k": k,
            }
            reset_u = 5 * m - r
            reset_bound = 4 * paths + (3 * reset_u) // 2
            # verify_reset_phase_extended.py proves the amortized reset
            # bound for at most five reset components.  Since every reset
            # consumes at least two holes, reset_u <= 10 is the exact safe
            # range of that audit.
            if m == 0:
                item["status"] = "eliminated"
                item["evidence"] = (
                    "global m=0 interval-coarsening/G-capacity proof"
                )
            elif (row == (4, 0, 0, 0, 0, 0)
                    and r in PROVED_M4_WEIGHTED_R):
                item["status"] = "eliminated"
                item["evidence"] = (
                    "exact weighted reset-phase capacity/template certificate"
                )
            elif row == (4, 0, 0, 0, 0, 0) and r == 6:
                item["status"] = "eliminated"
                item["evidence"] = (
                    "exact six-hidden-block incidence certificate"
                )
            elif row == (3, 0, 0, 1, 0, 0) and r <= 7:
                item["status"] = "eliminated"
                item["evidence"] = (
                    "exact sharp-trail pair/hidden-block certificate"
                )
            elif row == (3, 0, 1, 0, 0, 1):
                item["status"] = "eliminated"
                item["evidence"] = (
                    "weighted two-gap coarsening/phase certificate"
                )
            elif (a == 0 and b == 0 and reset_u <= 10 and
                    k > reset_bound):
                item["status"] = "eliminated"
                item["evidence"] = (
                    f"reset R1/R2: k={k}>{reset_bound} for tau<=p={paths}"
                )
            elif row in PROVED_M1_ROWS:
                item["status"] = "eliminated"
                item["evidence"] = PROVED_M1_ROWS[row]
            elif row in ACTIVE_M1_ROWS:
                item["status"] = "active"
                item["evidence"] = "m=1 exact macrotrail run"
            elif row == (2, 0, 0, 2, 0, 0) and r <= 2:
                item["status"] = "eliminated"
                if r == 0:
                    item["evidence"] = (
                        "exact sharp-template phase/orbit certificate"
                    )
                else:
                    item["evidence"] = (
                        "exact joined-component sharp-template certificate"
                    )
            elif row == (2, 0, 1, 1, 0, 1):
                item["status"] = "eliminated"
                item["evidence"] = (
                    "weighted two-gap coarsening/phase certificate"
                )
            elif row == (2, 0, 2, 0, 0, 2):
                item["status"] = "eliminated"
                item["evidence"] = (
                    "exact two-defect coarsening/phase certificate"
                )
            elif row in {
                    (2, 1, 1, 0, 0, 0),
                    (2, 2, 0, 0, 1, 0),
            }:
                item["status"] = "eliminated"
                item["evidence"] = (
                    "seam-free original-T-face retention plus weighted capacity"
                )
            else:
                item["status"] = "unresolved"
            result.setdefault((r, q, paths), []).append(item)
    return result


def registry():
    by_profile = refinements()
    output = []
    for profile in frontier_profiles():
        key = (profile["r"], profile["q"], profile["paths"])
        rows = by_profile.get(key, [])
        if not rows:
            status = "eliminated"
            evidence = "D=4 tuple registry/G-capacity leaves no refinement"
        elif all(row["status"] == "eliminated" for row in rows):
            status = "eliminated"
            evidence = "all tuple refinements eliminated"
        elif any(row["status"] == "active" for row in rows):
            status = "active"
            evidence = "at least one tuple refinement has an active exact run"
        elif any(row["status"] == "partial" for row in rows):
            status = "partial"
            evidence = "at least one tuple refinement is partially certified"
        else:
            status = "unresolved"
            evidence = ""
        output.append({
            "profile": {key: profile[key] for key in ("r", "q", "paths")},
            "status": status,
            "evidence": evidence,
            "refinement_count": len(rows),
            "refinements": rows,
        })
    assert len(output) == 55
    assert sum(len(item["refinements"]) for item in output) == 151
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--summary", action="store_true")
    args = parser.parse_args()
    data = registry()
    if args.summary:
        counts = {}
        for item in data:
            counts[item["status"]] = counts.get(item["status"], 0) + 1
        print(json.dumps({
            "profiles": len(data),
            "tuple_refinements": sum(len(x["refinements"]) for x in data),
            "profile_status_counts": counts,
            "eliminated_profiles": [x["profile"] for x in data
                                    if x["status"] == "eliminated"],
        }, indent=2, sort_keys=True))
    else:
        print(json.dumps(data, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
