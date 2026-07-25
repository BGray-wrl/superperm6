#!/usr/bin/env python3
"""Independent arithmetic audit of the capped-loss and D=4 registries."""

from __future__ import annotations

import hashlib
import itertools
import pathlib
from collections import Counter

import frontier_tuple_registry as recorded
from verify_superperm6_solution import CHECKS as MASTER_CHECKS


METHOD_CHECKERS = {
    "m0_coarsening_and_G": (
        "audit_m0_frontier_surgery.py", "audit_f_blocks.py",
    ),
    "reset_capacity": ("verify_reset_phase_capacity.py",),
    "m1_universal": ("verify_m1_low_hole_capacity.py",),
    "m2_r0": ("verify_frontier_m2_r0_templates.py",),
    "m2_r12": ("verify_frontier_m2_r12_joined_templates.py",),
    "m2_b1": ("verify_frontier_m2_b1_weighted_phase.py",),
    "m2_b2": ("verify_frontier_m2_b2_two_defect_phase.py",),
    "m2_topological": ("verify_m2_topological_cotree_bounds.py",),
    "m3_sharp": ("verify_frontier_m3_sharp_pair_payload.py",),
    "m3_b1": ("verify_frontier_m3_b1_weighted_phase.py",),
    "m4_hidden": ("verify_frontier_m4_r6_hidden_block.py",),
}


def ceil_div(left: int, right: int) -> int:
    return (left + right - 1) // right


def append_cost(left, right) -> int:
    for cost in range(1, 7):
        if left[cost:] == right[: 6 - cost]:
            return cost
    raise AssertionError("permutations always overlap at cost at most six")


def overlap_graph_audit():
    """Rebuild the exact cheap outgoing histogram and normalization arc."""

    states = tuple(itertools.permutations(range(6)))
    state_set = set(states)
    histogram = {1: 0, 2: 0, 3: 0}
    for state in states:
        outgoing = {cost: [] for cost in (1, 2, 3)}
        for target in states:
            cost = append_cost(state, target)
            if cost <= 3:
                outgoing[cost].append(target)
                histogram[cost] += 1
        assert tuple(map(len, outgoing.values())) == (1, 2, 6)
        assert outgoing[1] == [state[1:] + state[:1]]
        decomposable = state[2:] + state[:2]
        nondecomposable = state[2:] + state[1::-1]
        assert set(outgoing[2]) == {decomposable, nondecomposable}

        # If A(s)=R(x) for a run endpoint x, the retained cost-two target
        # of x is F(A(s)).
        run_endpoint = state
        next_start_same_class = state[1:] + state[:1]
        f_of_next = (
            next_start_same_class[1:5]
            + next_start_same_class[:1]
            + next_start_same_class[5:]
        )
        assert f_of_next == nondecomposable
        assert f_of_next in state_set
    assert histogram == {1: 720, 2: 1440, 3: 4320}
    return histogram


def cheap_profiles():
    result = []
    for r in range(30):
        for q in range(30):
            for paths in range(1, 30):
                loss = 120 + r + q + paths
                if loss > 149 or q < paths:
                    continue
                if r + q < 24 + ceil_div(r, 5):
                    continue
                x1 = 600 - r
                x2 = 120 + r - q
                x3 = q - paths
                if min(x1, x2, x3) < 0:
                    continue
                assert paths + x1 + x2 + x3 == 720
                result.append((r, q, paths, loss, x3))
    assert len(result) == 115
    return result


def complete_d4_rows():
    """Derive the tuple table from D=4 and b=a-2g+h."""

    rows = set()
    for m in range(5):
        for a in range(5):
            for b in range(5):
                for eta in range(5):
                    if m + a + b + eta != 4:
                        continue
                    for g in range(3):
                        for h in range(5):
                            if b != a - 2 * g + h:
                                continue
                            if a < 2 * g:
                                continue
                            rows.add((m, a, b, eta, g, h))
    # When m=0, u=5m-r forces r=a=0.  The other nominal rows cannot
    # correspond to a profile.  The b=0,eta=4 row is the clean 24-block
    # case discharged directly by the same m=0 G-capacity theorem.
    rows = {row for row in rows if row[0] != 0 or row[1] == 0}
    clean_m0 = (0, 0, 0, 4, 0, 0)
    assert clean_m0 in rows
    rows.remove(clean_m0)
    assert rows == set(recorded.D4_ROWS)
    return rows, clean_m0


def coverage_method(refinement):
    """Independently map one D=4 refinement to a replayed proof family."""

    m, a, b, eta, g, h, r, _ = refinement
    row = (m, a, b, eta, g, h)
    if m == 0:
        return "m0_coarsening_and_G"
    if m == 1:
        return "m1_universal"
    if row == (2, 0, 0, 2, 0, 0):
        if r == 0:
            return "m2_r0"
        if r <= 2:
            return "m2_r12"
        return "reset_capacity"
    if row == (2, 0, 1, 1, 0, 1):
        return "m2_b1"
    if row == (2, 0, 2, 0, 0, 2):
        return "m2_b2"
    if row in ((2, 1, 1, 0, 0, 0), (2, 2, 0, 0, 1, 0)):
        return "m2_topological"
    if row == (3, 0, 0, 1, 0, 0):
        return "m3_sharp" if r <= 7 else "reset_capacity"
    if row == (3, 0, 1, 0, 0, 1):
        return "m3_b1"
    if row == (4, 0, 0, 0, 0, 0):
        return "m4_hidden" if r == 6 else "reset_capacity"
    raise AssertionError(f"uncovered refinement {refinement}")


def main() -> int:
    cheap_histogram = overlap_graph_audit()
    profiles = cheap_profiles()
    frontier = {(r, q, p) for r, q, p, loss, _ in profiles if loss == 149}
    assert len(frontier) == 55
    for r, q, paths, loss, cost3 in profiles:
        deficit = 149 - loss
        assert cost3 >= deficit
        assert (r, q, paths + deficit) in frontier

    rows, clean_m0 = complete_d4_rows()
    expected_refinements = set()
    for m, a, b, eta, g, h in rows:
        for r in ((0,) if m == 0 else range(a, 5 * m + 1)):
            u = 5 * m - r
            if u < 0:
                continue
            k = 24 + m - r + a
            q = k + b
            paths = eta + 1
            if q < paths or (r, q, paths) not in frontier:
                continue
            expected_refinements.add((m, a, b, eta, g, h, r, k))
    assert len(expected_refinements) == 151
    clean_refinement = (*clean_m0, 0, 24)
    coverage_refinements = expected_refinements | {clean_refinement}
    coverage = Counter(map(coverage_method, coverage_refinements))
    assert set(coverage) == {
        "m0_coarsening_and_G",
        "m1_universal",
        "m2_r0",
        "m2_r12",
        "m2_b1",
        "m2_b2",
        "m2_topological",
        "m3_sharp",
        "m3_b1",
        "m4_hidden",
        "reset_capacity",
    }
    assert sum(coverage.values()) == 152
    replayed_checkers = {item[1] for item in MASTER_CHECKS}
    assert set(coverage) == set(METHOD_CHECKERS)
    assert {
        checker
        for checkers in METHOD_CHECKERS.values()
        for checker in checkers
    } <= replayed_checkers

    ledger = recorded.registry()
    actual_refinements = {
        (
            row["m"], row["a"], row["b"], row["eta"], row["g"],
            row["h"], row["r"], row["k"],
        )
        for item in ledger for row in item["refinements"]
    }
    assert actual_refinements == expected_refinements
    assert len(ledger) == 55
    assert all(item["status"] == "eliminated" for item in ledger)
    assert all(
        row["status"] == "eliminated" and row.get("evidence")
        for item in ledger for row in item["refinements"]
    )
    empty = [item for item in ledger if not item["refinements"]]
    assert len(empty) == 1
    assert empty[0]["profile"] == {"r": 0, "q": 24, "paths": 5}

    source = pathlib.Path(__file__)
    print(
        "FRONTIER_REGISTRY_VERIFY_OK",
        "cheap_arcs", cheap_histogram,
        "profiles", len(profiles),
        "frontier", len(frontier),
        "d4_rows", len(rows) + 1,
        "refinements", len(expected_refinements),
        "coverage", dict(sorted(coverage.items())),
        "clean_m0", clean_m0,
        "verifier_sha256", hashlib.sha256(source.read_bytes()).hexdigest(),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
