#!/usr/bin/env python3
"""Static SAT certificates for all normalized length-868 equality slices.

After the minimum-weight/maximum-cost-one normalization, no rotation-type
cost-two edge p->R^2(p) occurs.  At length 868 all remaining inter-run
connectors have cost at most three.  If r is the number of extra cost-one runs,
the 719 path edges have the forced histogram

    cost 1: 600-r,  cost 2: 95+2r,  cost 3: 24-r,

where 0 <= r <= 5 in the structural equality residual.  This program encodes
the complete 720-permutation Hamiltonian path on the resulting sparse graph,
with no block-family assumptions.  Running all six r values is therefore an
independent exhaustive check of the whole normalized L=868 equality case.
"""

import argparse
import hashlib
import itertools
import json
import pathlib
import subprocess
import sys
import time

from exact_path_sat import CNFWriter, append_cost, exactly_one


DUMMY = -1


def rotate(p, k=1):
    return p[k:] + p[:k]


def sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        while True:
            block = stream.read(1 << 20)
            if not block:
                return digest.hexdigest()
            digest.update(block)


def exact_cardinality(writer, literals, target):
    """Equivalence threshold counter, then require sum == target."""
    literals = list(literals)
    n = len(literals)
    if target < 0 or target > n:
        writer.clause([])
        return
    if target == 0:
        for literal in literals:
            writer.clause([-literal])
        return
    # threshold[i][j-1] <-> at least j true among the first i inputs.
    # Only thresholds through target+1 are needed to assert exact target.
    width = min(n, target + 1)
    previous = []
    for i, x in enumerate(literals, 1):
        current = writer.new_vars(min(i, width))
        # j=1: current <-> previous(j=1) OR x.
        if previous:
            a, y = previous[0], current[0]
            writer.clause([-a, y])
            writer.clause([-x, y])
            writer.clause([-y, a, x])
        else:
            writer.clause([-x, current[0]])
            writer.clause([-current[0], x])
        for j in range(2, len(current) + 1):
            y = current[j - 1]
            b = previous[j - 2]  # at least j-1 before x
            if j <= len(previous):
                a = previous[j - 1]  # already at least j
                # y <-> a OR (x AND b).
                writer.clause([-a, y])
                writer.clause([-x, -b, y])
                writer.clause([-y, a, x])
                writer.clause([-y, a, b])
            else:
                # y <-> x AND b.
                writer.clause([-y, x])
                writer.clause([-y, b])
                writer.clause([-x, -b, y])
        previous = current
    writer.clause([previous[target - 1]])
    if target < len(previous):
        writer.clause([-previous[target]])


def add_increment(writer, rank):
    bits = len(rank)
    inc = writer.new_vars(bits)
    carry = writer.new_vars(bits - 1)
    writer.clause([rank[0], inc[0]])
    writer.clause([-rank[0], -inc[0]])
    writer.clause([-carry[0], rank[0]])
    writer.clause([carry[0], -rank[0]])
    for b in range(2, bits):
        out, left, right = carry[b - 1], carry[b - 2], rank[b - 1]
        writer.clause([-out, left])
        writer.clause([-out, right])
        writer.clause([-left, -right, out])
    for b in range(1, bits):
        a, c, y = rank[b], carry[b - 1], inc[b]
        writer.clause([-a, -c, -y])
        writer.clause([a, c, -y])
        writer.clause([a, -c, y])
        writer.clause([-a, c, y])
    return inc


def instance():
    perms = list(itertools.permutations(range(6)))
    arcs = []
    incoming = [[] for _ in perms]
    outgoing = [[] for _ in perms]
    by_cost = {1: [], 2: [], 3: []}
    return perms, arcs, incoming, outgoing, by_cost


def generate_cnf(path, r):
    if r not in range(6):
        raise ValueError("the equality residual has 0 <= r <= 5")
    perms, arcs, incoming, outgoing, by_cost = instance()
    writer = CNFWriter(path)
    writer.comment("normalized complete L=868 equality slice r=%d" % r)
    writer.comment("rotation-type cost-two arcs are excluded")

    # Sparse real arcs of costs one, cross-class two, and three.  The fixed
    # normalized start is permutation 012345, index zero, so no real arc may
    # enter it.
    for u, p in enumerate(perms):
        rotation_two = rotate(p, 2)
        for v in range(1, len(perms)):
            if u == v:
                continue
            q = perms[v]
            cost = append_cost(p, q)
            if cost not in (1, 2, 3):
                continue
            if cost == 2 and q == rotation_two:
                continue
            edge = writer.new_var()
            arcs.append((u, v, edge, cost))
            outgoing[u].append(edge)
            incoming[v].append(edge)
            by_cost[cost].append(edge)

    end = [0] * len(perms)
    for u in range(1, len(perms)):
        end[u] = writer.new_var()
        outgoing[u].append(end[u])

    # Path degree equations; dummy->identity is implicit.
    for u in range(len(perms)):
        exactly_one(writer, outgoing[u])
    for v in range(1, len(perms)):
        exactly_one(writer, incoming[v])
    exactly_one(writer, (end[u] for u in range(1, len(perms))))

    expected = {1: 600 - r, 2: 95 + 2 * r, 3: 24 - r}
    # Real path edges total 719 by degree.  Fixing costs two and three forces
    # the stated cost-one count as a cross-check.
    exact_cardinality(writer, by_cost[2], expected[2])
    exact_cardinality(writer, by_cost[3], expected[3])

    # Consecutive ten-bit ranks give one static Hamiltonian component.
    bits = 10
    rank = [writer.new_vars(bits) for _ in perms]
    incremented = [add_increment(writer, row) for row in rank]
    for bit in rank[0]:
        writer.clause([-bit])
    for u, v, edge, _ in arcs:
        for b in range(bits):
            writer.clause([-edge, -incremented[u][b], rank[v][b]])
            writer.clause([-edge, incremented[u][b], -rank[v][b]])
    for u in range(1, len(perms)):
        for b in range(bits):
            writer.clause([-end[u], rank[u][b] if (719 >> b) & 1
                           else -rank[u][b]])

    writer.comment("real-arcs=%d c1=%d c2=%d c3=%d" %
                   (len(arcs), len(by_cost[1]), len(by_cost[2]),
                    len(by_cost[3])))
    writer.close()
    return {
        "r": r,
        "expected_edge_histogram": expected,
        "real_arcs": len(arcs),
        "available_cost1_arcs": len(by_cost[1]),
        "available_cross_cost2_arcs": len(by_cost[2]),
        "available_cost3_arcs": len(by_cost[3]),
        "variables": writer.variables,
        "clauses": writer.clauses,
        "bytes": pathlib.Path(path).stat().st_size,
        "cnf_sha256": sha256(path),
    }


def solve_one(args, r):
    work = pathlib.Path(args.work) / ("r%d" % r)
    work.mkdir(parents=True, exist_ok=True)
    cnf = work / "equality-868.cnf"
    proof = work / "final.lrat"
    stats = generate_cnf(cnf, r)
    print(json.dumps(stats, sort_keys=True), flush=True)
    if args.generate_only:
        return True
    command = [args.solver, "--unsat", "--quiet"]
    if args.proof:
        command += ["--lrat", "--no-binary", "--checkproof=2"]
    command.append(str(cnf))
    if args.proof:
        command.append(str(proof))
    before = time.monotonic()
    with (work / "solver.out").open("w") as output:
        result = subprocess.run(command, stdout=output,
                                stderr=subprocess.STDOUT, check=False)
    elapsed = time.monotonic() - before
    record = {"r": r, "solver": command, "solver_exit": result.returncode,
              "seconds": round(elapsed, 6)}
    if args.proof and proof.exists():
        record.update({"proof_bytes": proof.stat().st_size,
                       "proof_sha256": sha256(proof),
                       "internally_checked_lrat": result.returncode == 20})
    print(json.dumps(record, sort_keys=True), flush=True)
    return result.returncode == 20


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", required=True)
    parser.add_argument("--r", type=int, choices=range(6),
                        help="one slice; omitted means all six")
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--proof", action="store_true")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args(argv)
    slices = [args.r] if args.r is not None else list(range(6))
    success = True
    for r in slices:
        success &= solve_one(args, r)
    return 0 if success else 1


if __name__ == "__main__":
    sys.exit(main())
