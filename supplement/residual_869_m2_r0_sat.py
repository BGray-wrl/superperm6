#!/usr/bin/env python3
"""Exact SAT encoding of the length-869 m=2,a=b=eta=0,r=0 slice.

Here 26 touched F-orbits contain 120 selected cuts and ten holes.  In each
touched orbit the selected cuts form one nonempty cyclic interval; that
interval is one cost-2 chain.  The 26 chains cover the 120 rotation classes
exactly once and all 25 inter-chain connectors have cost three.
"""

from __future__ import annotations

import argparse
import itertools
import json
import pathlib
import subprocess
import time

from equality_868_path_sat import exact_cardinality
from exact_path_sat import CNFWriter, append_cost, exactly_one
from residual_868_sat import (
    F,
    add_increment_circuit,
    canonical_rotation,
    cost3_targets,
    rotate,
    sha256,
)


def make_instance():
    perms = list(itertools.permutations(range(6)))
    state_class_names = sorted({canonical_rotation(p) for p in perms})
    class_index = {p: i for i, p in enumerate(state_class_names)}
    state_class = {p: class_index[canonical_rotation(p)] for p in perms}
    unseen = set(perms)
    blocks = []
    while unseen:
        p = min(unseen)
        orbit = []
        q = p
        for _ in range(5):
            orbit.append(q)
            unseen.remove(q)
            q = F(q)
        assert q == p
        blocks.append(tuple(orbit))

    candidates = []
    by_block = [[] for _ in blocks]
    by_start = {}
    for b, orbit in enumerate(blocks):
        for phase in range(5):
            for length in range(1, 6):
                states = tuple(orbit[(phase + step) % 5] for step in range(length))
                candidate = {
                    "block": b,
                    "states": states,
                    "covered": tuple(state_class[p] for p in states),
                    "start": states[0],
                    "last": states[-1],
                }
                assert len(set(candidate["covered"])) == length
                i = len(candidates)
                candidates.append(candidate)
                by_block[b].append(i)
                by_start.setdefault(candidate["start"], []).append(i)
    assert len(blocks) == 144
    assert len(candidates) == 3600
    assert all(len(group) == 25 for group in by_block)
    assert len(by_start) == 720 and all(len(group) == 5 for group in by_start.values())
    return perms, state_class_names, candidates, by_block, by_start


def generate(path):
    perms, classes, candidates, by_block, by_start = make_instance()
    writer = CNFWriter(path)
    writer.comment("exact L=869 structural slice m=2 a=b=eta=0 r=0")
    selected = writer.new_vars(len(candidates))

    # One nonempty interval per touched block, and exactly 26 touched blocks.
    for group in by_block:
        for left, right in itertools.combinations(group, 2):
            writer.clause([-selected[left], -selected[right]])
    exact_cardinality(writer, selected, 26)

    covering = [[] for _ in classes]
    for i, candidate in enumerate(candidates):
        for c in candidate["covered"]:
            covering[c].append(selected[i])
    # In each of the six incident blocks, a fixed state lies in l of the five
    # cyclic intervals of length l, for 1+2+3+4+5=15 variants.
    assert all(len(group) == 90 for group in covering)
    for group in covering:
        exactly_one(writer, group)

    outgoing = [[] for _ in candidates]
    incoming = [[] for _ in candidates]
    arcs = []
    for i, candidate in enumerate(candidates):
        endpoint = rotate(candidate["last"], 5)
        for target_start in cost3_targets(endpoint):
            assert append_cost(endpoint, target_start) == 3
            for j in by_start[target_start]:
                if i == j:
                    continue
                edge = writer.new_var()
                outgoing[i].append(edge)
                incoming[j].append(edge)
                arcs.append((i, j, edge))

    start = writer.new_vars(len(candidates))
    end = writer.new_vars(len(candidates))
    exactly_one(writer, start)
    exactly_one(writer, end)
    identity = tuple(range(6))
    allowed_starts = set(by_start[identity])
    writer.clause([start[i] for i in sorted(allowed_starts)])
    for i in range(len(candidates)):
        if i not in allowed_starts:
            writer.clause([-start[i]])
        outs = [end[i]] + outgoing[i]
        ins = [start[i]] + incoming[i]
        writer.clause([-selected[i]] + outs)
        writer.clause([-selected[i]] + ins)
        for literal in outs + ins:
            writer.clause([-literal, selected[i]])
        # Sequential encodings would be smaller, but these degrees are at
        # most 31 and pairwise clauses keep the checker transparent.
        for left, right in itertools.combinations(outs, 2):
            writer.clause([-left, -right])
        for left, right in itertools.combinations(ins, 2):
            writer.clause([-left, -right])

    rank = [writer.new_vars(5) for _ in candidates]
    incremented = [add_increment_circuit(writer, row) for row in rank]
    for i in range(len(candidates)):
        for bit in rank[i]:
            writer.clause([-start[i], -bit])
        for bit, literal in enumerate(rank[i]):
            writer.clause([-end[i], literal if (25 >> bit) & 1 else -literal])
    for i, j, edge in arcs:
        for bit in range(5):
            writer.clause([-edge, -incremented[i][bit], rank[j][bit]])
            writer.clause([-edge, incremented[i][bit], -rank[j][bit]])

    writer.close()
    return {
        "candidates": len(candidates),
        "arcs": len(arcs),
        "variables": writer.variables,
        "clauses": writer.clauses,
        "bytes": pathlib.Path(path).stat().st_size,
        "sha256": sha256(path),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", required=True)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--seconds", type=int, default=0)
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args()
    work = pathlib.Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    cnf = work / "residual-869-m2-r0.cnf"
    stats = generate(cnf)
    print(json.dumps(stats, sort_keys=True), flush=True)
    if args.generate_only:
        return
    command = [args.solver, "--quiet"]
    if args.seconds:
        command += ["-t", str(args.seconds)]
    command.append(str(cnf))
    before = time.monotonic()
    result = subprocess.run(command, check=False)
    print("EXIT", result.returncode, "SECONDS", time.monotonic() - before)


if __name__ == "__main__":
    main()
