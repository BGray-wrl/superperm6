#!/usr/bin/env python3
"""Static SAT checker for all m=1,a=b=eta=0 length-868 split slices.

Fix B* by relabeling.  Twenty-five distinct F-blocks have completion incidence
1+B*.  Nonexcess rotation classes select one cut; the five excess classes
select one or two, with exactly r split classes.  For every selected run start
s, the variable A(s) is its next selected cut in that rotation class, so the
only normalized cost-two successor is T(s)=F(A(s)).  Cost-three successors are
enumerated from the actual run endpoint R^-1 A(s).

Exactly 24-r cost-three edges and all remaining cost-two edges form one path
through the 120+r selected runs.  The formula therefore covers the complete
r-th split residual without explicitly guessing its quotient forest or chain
phases.  Use r=0 as an independent cross-check of residual_868_sat.py and
r=1,...,5 for the corrected split families.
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
from equality_868_path_sat import exact_cardinality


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


def at_most_one(writer, literals):
    literals = list(literals)
    if len(literals) <= 1:
        return
    if len(literals) == 2:
        writer.clause([-literals[0], -literals[1]])
        return
    seq = writer.new_vars(len(literals) - 1)
    for i in range(len(literals) - 1):
        writer.clause([-literals[i], seq[i]])
    for i in range(1, len(literals) - 1):
        writer.clause([-seq[i - 1], seq[i]])
    for i in range(1, len(literals)):
        writer.clause([-literals[i], -seq[i - 1]])


def conditional_exactly_one(writer, condition, literals):
    literals = list(literals)
    writer.clause([-condition] + literals)
    for literal in literals:
        writer.clause([-literal, condition])
    at_most_one(writer, literals)


def exactly_two_indicator(writer, literals, indicator):
    """Inputs have weight one or two; indicator iff their weight is two."""
    literals = list(literals)
    writer.clause(literals)  # at least one
    for triple in itertools.combinations(literals, 3):
        writer.clause([-x for x in triple])
    # Any true pair forces the indicator.
    for left, right in itertools.combinations(literals, 2):
        writer.clause([-left, -right, indicator])
    # If indicator is true, at least two inputs are true.
    for omitted in range(len(literals)):
        writer.clause([-indicator] +
                      literals[:omitted] + literals[omitted + 1:])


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


def cost3_targets(endpoint):
    prefix = endpoint[-3:]
    remainder = tuple(sorted(set(range(6)) - set(prefix)))
    result = [prefix + tail for tail in itertools.permutations(remainder)]
    assert all(append_cost(endpoint, q) == 3 for q in result)
    return result


def make_instance():
    perms = list(itertools.permutations(range(6)))
    index = {p: i for i, p in enumerate(perms)}
    class_names = sorted({canonical_rotation(p) for p in perms})
    class_index = {p: i for i, p in enumerate(class_names)}
    state_class = [class_index[canonical_rotation(p)] for p in perms]
    class_states = [[] for _ in class_names]
    for i, c in enumerate(state_class):
        class_states[c].append(i)

    unseen = set(range(720))
    blocks = []
    state_block = [None] * 720
    while unseen:
        s = min(unseen)
        orbit = []
        p = perms[s]
        for _ in range(5):
            i = index[p]
            orbit.append(i)
            unseen.remove(i)
            p = F(p)
        assert index[p] == s
        b = len(blocks)
        for i in orbit:
            state_block[i] = b
        classes = tuple(state_class[i] for i in orbit)
        assert len(set(classes)) == 5
        blocks.append({"states": tuple(orbit), "classes": classes})
    assert len(blocks) == 144
    bstar = state_block[index[tuple(range(6))]]
    excess = frozenset(blocks[bstar]["classes"])
    return {
        "perms": perms, "index": index, "classes": class_names,
        "state_class": state_class, "class_states": class_states,
        "blocks": blocks, "state_block": state_block,
        "bstar": bstar, "excess": excess,
    }


def generate_cnf(path, r):
    if r not in range(6):
        raise ValueError("expected 0 <= r <= 5")
    data = make_instance()
    writer = CNFWriter(path)
    writer.comment("structural L=868 m=1 a=b=eta=0 split slice r=%d" % r)
    writer.comment("Bstar is fixed to the F-block containing 012345")

    block_selected = writer.new_vars(144)
    cut_selected = writer.new_vars(720)

    # Completion incidence 1+B* selects exactly 25 distinct F-blocks.
    incident_blocks = [[] for _ in data["classes"]]
    for b, block in enumerate(data["blocks"]):
        for c in block["classes"]:
            incident_blocks[c].append(block_selected[b])
    assert all(len(group) == 6 for group in incident_blocks)
    for c, group in enumerate(incident_blocks):
        if c in data["excess"]:
            # Transparent exact-two on six block variables.
            for triple in itertools.combinations(group, 3):
                writer.clause([-x for x in triple])
            for omitted in range(6):
                writer.clause(group[:omitted] + group[omitted + 1:])
        else:
            exactly_one(writer, group)

    # A cut can be selected only from a selected completion block, and every
    # selected block must meet S (so M really is 25).
    for s in range(720):
        writer.clause([-cut_selected[s], block_selected[data["state_block"][s]]])
    for b, block in enumerate(data["blocks"]):
        writer.clause([-block_selected[b]] +
                      [cut_selected[s] for s in block["states"]])

    split = []
    for c, states in enumerate(data["class_states"]):
        literals = [cut_selected[s] for s in states]
        if c in data["excess"]:
            indicator = writer.new_var()
            split.append(indicator)
            exactly_two_indicator(writer, literals, indicator)
        else:
            exactly_one(writer, literals)
    assert len(split) == 5
    exact_cardinality(writer, split, r)

    # A-choice variables.  For selected s exactly one a in its cyclic class is
    # chosen.  If s is the sole cut then a=s; if {s,a} are the two cuts, both
    # directed choices are forced by the same clauses and the class at-most-2.
    a_choice = {}
    choices_from = [[] for _ in range(720)]
    for s in range(720):
        c = data["state_class"][s]
        for a in data["class_states"][c]:
            variable = writer.new_var()
            a_choice[s, a] = variable
            choices_from[s].append(variable)
            writer.clause([-variable, cut_selected[s]])
            writer.clause([-variable, cut_selected[a]])
            if a == s:
                for other in data["class_states"][c]:
                    if other != s:
                        writer.clause([-variable, -cut_selected[other]])
        conditional_exactly_one(writer, cut_selected[s], choices_from[s])

    # For each (s,a), enumerate T(s)=F(a) and all six exact cost-3 targets from
    # the true run endpoint R^-1(a).  The route edge is conditional on A(s)=a.
    outgoing = [[] for _ in range(720)]
    incoming = [[] for _ in range(720)]
    arcs = []
    cost3_edges = []
    for s in range(720):
        c = data["state_class"][s]
        for a in data["class_states"][c]:
            choice = a_choice[s, a]
            target = data["index"][F(data["perms"][a])]
            if target != s:
                edge = writer.new_var()
                writer.clause([-edge, choice])
                writer.clause([-edge, cut_selected[target]])
                outgoing[s].append(edge)
                incoming[target].append(edge)
                arcs.append((s, target, edge, 2))
            endpoint = rotate(data["perms"][a], 5)
            for q in cost3_targets(endpoint):
                target = data["index"][q]
                if target == s:
                    continue
                edge = writer.new_var()
                writer.clause([-edge, choice])
                writer.clause([-edge, cut_selected[target]])
                outgoing[s].append(edge)
                incoming[target].append(edge)
                arcs.append((s, target, edge, 3))
                cost3_edges.append(edge)

    start = writer.new_vars(720)
    end = writer.new_vars(720)
    exactly_one(writer, start)
    exactly_one(writer, end)
    for s in range(720):
        conditional_exactly_one(writer, cut_selected[s],
                                [end[s]] + outgoing[s])
        conditional_exactly_one(writer, cut_selected[s],
                                [start[s]] + incoming[s])
    exact_cardinality(writer, cost3_edges, 24 - r)

    # Seven-bit consecutive ranks: at most 125 runs are selected, below the
    # modulus 128.  The endpoint position is 119+r.
    rank = [writer.new_vars(7) for _ in range(720)]
    incremented = [add_increment(writer, row) for row in rank]
    final_rank = 119 + r
    for s in range(720):
        for bit in rank[s]:
            writer.clause([-start[s], -bit])
        for b, bit in enumerate(rank[s]):
            writer.clause([-end[s], bit if (final_rank >> b) & 1 else -bit])
    for s, target, edge, _ in arcs:
        for b in range(7):
            writer.clause([-edge, -incremented[s][b], rank[target][b]])
            writer.clause([-edge, incremented[s][b], -rank[target][b]])

    writer.comment("blocks=144 cuts=720 arcs=%d cost3-arcs=%d" %
                   (len(arcs), len(cost3_edges)))
    writer.close()
    return {
        "r": r,
        "selected_runs": 120 + r,
        "required_cost2_edges": 95 + 2 * r,
        "required_cost3_edges": 24 - r,
        "available_route_arcs": len(arcs),
        "available_cost3_arcs": len(cost3_edges),
        "variables": writer.variables,
        "clauses": writer.clauses,
        "bytes": pathlib.Path(path).stat().st_size,
        "cnf_sha256": sha256(path),
        "bstar": data["bstar"],
        "excess_classes": sorted(data["excess"]),
    }


def run_slice(args, r):
    work = pathlib.Path(args.work) / ("r%d" % r)
    work.mkdir(parents=True, exist_ok=True)
    cnf = work / "residual-868-split.cnf"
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
    parser.add_argument("--r", type=int, choices=range(6))
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--proof", action="store_true")
    parser.add_argument("--generate-only", action="store_true")
    args = parser.parse_args(argv)
    slices = [args.r] if args.r is not None else list(range(6))
    success = True
    for r in slices:
        success &= run_slice(args, r)
    return 0 if success else 1


if __name__ == "__main__":
    sys.exit(main())
