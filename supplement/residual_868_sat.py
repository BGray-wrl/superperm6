#!/usr/bin/env python3
"""Proof-producing SAT checker for the r=0 length-868 equality residual.

This encodes exactly the r=0 part of the residual m=1,a=b=eta=0 family after
fixing the excess insertion block B* by symbol relabeling.  It does not
enumerate heuristic routes or impose reversal symmetry.  The r=1,...,5 split
slices are separate residual families and are not claimed here.

The selected 25 distinct F-orbits have completion incidence one on every
rotation class and one additional incidence on each of B*'s five classes.
Each selected orbit is either a phased full length-5 F-chain or the unique
length-4 chain obtained by deleting one hole.  The selected chains cover every
rotation class exactly once and are joined into one 25-chain path using only
cost-3 connectors.  Binary consecutive ranks make connectivity static, so an
UNSAT result has a single standard LRAT certificate.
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


def rotate(p, k=1):
    return p[k:] + p[:k]


def F(p):
    return p[1:5] + p[:1] + p[5:]


def canonical_rotation(p):
    return min(rotate(p, k) for k in range(6))


def sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        while True:
            block = stream.read(1 << 20)
            if not block:
                return digest.hexdigest()
            digest.update(block)


def exactly_two(writer, literals):
    """Small transparent exact-two encoding (the input length is six)."""
    literals = list(literals)
    if len(literals) < 2:
        writer.clause([])
        return
    # At most two: no triple can be simultaneously true.
    for triple in itertools.combinations(literals, 3):
        writer.clause([-x for x in triple])
    # At least two: after deleting any one literal, some remaining literal is
    # true.  This family is violated precisely by assignments of weight <= 1.
    for omitted in range(len(literals)):
        writer.clause(literals[:omitted] + literals[omitted + 1:])


def instance():
    perms = list(itertools.permutations(range(6)))
    permutation_index = {p: i for i, p in enumerate(perms)}
    class_names = sorted({canonical_rotation(p) for p in perms})
    class_index = {p: i for i, p in enumerate(class_names)}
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
        assert q == p and len(set(orbit)) == 5
        classes = tuple(state_class[q] for q in orbit)
        assert len(set(classes)) == 5
        blocks.append({"orbit": tuple(orbit), "classes": classes})
    assert len(blocks) == 144

    identity = tuple(range(6))
    bstar = next(i for i, block in enumerate(blocks)
                 if identity in block["orbit"])
    excess_classes = frozenset(blocks[bstar]["classes"])

    # Five full phases and five possible holes per block.  A hole at h leaves
    # F^(h+1)h,...,F^(h+4)h and hence has a forced chain phase.
    candidates = []
    by_block = [[] for _ in blocks]
    by_start = {}
    for b, block in enumerate(blocks):
        orbit = block["orbit"]
        for phase in range(5):
            states = tuple(orbit[(phase + k) % 5] for k in range(5))
            candidate = {
                "block": b, "kind": "full", "phase": phase,
                "states": states,
                "covered": frozenset(state_class[p] for p in states),
                "start": states[0], "last": states[-1],
            }
            i = len(candidates)
            candidates.append(candidate)
            by_block[b].append(i)
            by_start.setdefault(candidate["start"], []).append(i)
        for hole in range(5):
            states = tuple(orbit[(hole + 1 + k) % 5] for k in range(4))
            candidate = {
                "block": b, "kind": "hole", "phase": hole,
                "states": states,
                "covered": frozenset(state_class[p] for p in states),
                "start": states[0], "last": states[-1],
            }
            i = len(candidates)
            candidates.append(candidate)
            by_block[b].append(i)
            by_start.setdefault(candidate["start"], []).append(i)

    assert len(candidates) == 1440
    assert all(len(group) == 10 for group in by_block)
    assert len(by_start) == 720 and all(len(v) == 2 for v in by_start.values())
    return {
        "perms": perms,
        "permutation_index": permutation_index,
        "classes": class_names,
        "state_class": state_class,
        "blocks": blocks,
        "bstar": bstar,
        "excess_classes": excess_classes,
        "candidates": candidates,
        "by_block": by_block,
        "by_start": by_start,
    }


def add_increment_circuit(writer, rank):
    """Return little-endian bits for rank+1 modulo 32."""
    bits = len(rank)
    incremented = writer.new_vars(bits)
    carry = writer.new_vars(bits - 1)
    writer.clause([rank[0], incremented[0]])
    writer.clause([-rank[0], -incremented[0]])
    writer.clause([-carry[0], rank[0]])
    writer.clause([carry[0], -rank[0]])
    for b in range(2, bits):
        out, left, right = carry[b - 1], carry[b - 2], rank[b - 1]
        writer.clause([-out, left])
        writer.clause([-out, right])
        writer.clause([-left, -right, out])
    for b in range(1, bits):
        a, c, y = rank[b], carry[b - 1], incremented[b]
        writer.clause([-a, -c, -y])
        writer.clause([a, c, -y])
        writer.clause([a, -c, y])
        writer.clause([-a, c, y])
    return incremented


def cost3_targets(endpoint):
    prefix = endpoint[-3:]
    remainder = tuple(sorted(set(range(6)) - set(prefix)))
    return [prefix + tail for tail in itertools.permutations(remainder)]


def generate_cnf(path):
    data = instance()
    blocks = data["blocks"]
    candidates = data["candidates"]
    writer = CNFWriter(path)
    writer.comment("exact structural L=868 residual r=0 m=1 a=b=eta=0")
    writer.comment("Bstar fixed by relabeling to block containing 012345")

    selected_block = writer.new_vars(len(blocks))
    selected = writer.new_vars(len(candidates))

    # A selected block chooses exactly one full phase or one hole.  Conversely
    # no candidate can be selected unless its block is selected.
    for b, group in enumerate(data["by_block"]):
        writer.clause([-selected_block[b]] + [selected[i] for i in group])
        for i in group:
            writer.clause([-selected[i], selected_block[b]])
        # Conditional at-most-one among the ten variants.
        variants = [selected[i] for i in group]
        for left, right in itertools.combinations(variants, 2):
            writer.clause([-left, -right])

    # Completion incidence is 1 on all classes and an additional 1 on B*.
    incident_blocks = [[] for _ in data["classes"]]
    for b, block in enumerate(blocks):
        for c in block["classes"]:
            incident_blocks[c].append(selected_block[b])
    assert all(len(group) == 6 for group in incident_blocks)
    for c, group in enumerate(incident_blocks):
        if c in data["excess_classes"]:
            exactly_two(writer, group)
        else:
            exactly_one(writer, group)

    # The non-hole cuts cover each of the 120 rotation classes exactly once.
    covering_candidates = [[] for _ in data["classes"]]
    for i, candidate in enumerate(candidates):
        for c in candidate["covered"]:
            covering_candidates[c].append(selected[i])
    assert all(len(group) == 54 for group in covering_candidates)
    for group in covering_candidates:
        exactly_one(writer, group)

    # Sparse cost-3 connector arcs.  Every permutation is the start of exactly
    # two candidate types, so each candidate has exactly twelve raw targets.
    outgoing = [[] for _ in candidates]
    incoming = [[] for _ in candidates]
    arcs = []
    for i, candidate in enumerate(candidates):
        endpoint = rotate(candidate["last"], 5)
        for target_start in cost3_targets(endpoint):
            assert append_cost(endpoint, target_start) == 3
            for j in data["by_start"][target_start]:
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
    for i in range(len(candidates)):
        outs = [end[i]] + outgoing[i]
        ins = [start[i]] + incoming[i]
        writer.clause([-selected[i]] + outs)
        writer.clause([-selected[i]] + ins)
        # All incident routing literals imply selection, and at most one is
        # chosen in each direction.
        for edge in outs + ins:
            writer.clause([-edge, selected[i]])
        for left, right in itertools.combinations(outs, 2):
            writer.clause([-left, -right])
        for left, right in itertools.combinations(ins, 2):
            writer.clause([-left, -right])

    # Static connectivity: selected arcs increment a five-bit rank, the unique
    # start is rank 0, and the unique end is rank 24.  Since 25 nodes are
    # selected by the incidence equations, this is exactly one path.
    rank = [writer.new_vars(5) for _ in candidates]
    incremented = [add_increment_circuit(writer, row) for row in rank]
    for i in range(len(candidates)):
        for bit in rank[i]:
            writer.clause([-start[i], -bit])
        for b, bit in enumerate(rank[i]):
            writer.clause([-end[i], bit if (24 >> b) & 1 else -bit])
    for i, j, edge in arcs:
        for b in range(5):
            writer.clause([-edge, -incremented[i][b], rank[j][b]])
            writer.clause([-edge, incremented[i][b], -rank[j][b]])

    writer.comment("blocks=144 candidates=1440 arcs=%d" % len(arcs))
    writer.close()
    stats = {
        "blocks": len(blocks),
        "candidates": len(candidates),
        "full_candidates": sum(c["kind"] == "full" for c in candidates),
        "hole_candidates": sum(c["kind"] == "hole" for c in candidates),
        "cost3_arcs": len(arcs),
        "variables": writer.variables,
        "clauses": writer.clauses,
        "bytes": pathlib.Path(path).stat().st_size,
        "cnf_sha256": sha256(path),
        "bstar": data["bstar"],
        "excess_classes": sorted(data["excess_classes"]),
    }
    return stats


def run_solver(args, cnf, output, proof=None):
    command = [args.solver, "--unsat", "--quiet"]
    if proof:
        command += ["--lrat", "--no-binary", "--checkproof=2"]
    command.append(str(cnf))
    if proof:
        command.append(str(proof))
    before = time.monotonic()
    with open(output, "w") as stream:
        result = subprocess.run(command, stdout=stream,
                                stderr=subprocess.STDOUT, check=False)
    elapsed = time.monotonic() - before
    return result.returncode, elapsed, command


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", required=True)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--proof")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args(argv)
    work = pathlib.Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    cnf = work / "residual-868.cnf"
    stats = generate_cnf(cnf)
    print(json.dumps(stats, indent=2, sort_keys=True), flush=True)
    if args.generate_only:
        return 0
    code, elapsed, command = run_solver(args, cnf, work / "solver.out")
    print(json.dumps({"solver": command, "solver_exit": code,
                      "seconds": round(elapsed, 6)}, indent=2), flush=True)
    if code not in (10, 20):
        return 2
    if code == 10:
        print("SAT: residual family is nonempty; decode not yet implemented")
        return 1
    if args.proof:
        proof = pathlib.Path(args.proof)
        proof.parent.mkdir(parents=True, exist_ok=True)
        pcode, pelapsed, pcommand = run_solver(
            args, cnf, work / "proof-solver.out", proof=proof)
        if pcode != 20:
            raise RuntimeError("proof-producing rerun did not return UNSAT")
        print(json.dumps({
            "proof_command": pcommand,
            "proof_seconds": round(pelapsed, 6),
            "proof_bytes": proof.stat().st_size,
            "proof_sha256": sha256(proof),
            "internally_checked_lrat": True,
        }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
