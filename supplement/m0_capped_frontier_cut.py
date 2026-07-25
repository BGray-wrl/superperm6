#!/usr/bin/env python3
"""Lazy exact cycle-cut certificates for the normalized m=0 frontier.

The 120 vertices are the cost-one runs of one canonical exact F-block cover.
Degree equations and the fixed cost histogram give a disjoint union of paths
and directed cycles.  Seed clauses negate explicit short cycles; learned
boundary clauses require every nonempty proper vertex set to have a path end
or an edge leaving it (and dually a start or entering edge).  Thus an UNSAT
terminal CNF is a conventional certificate that the requested acyclic path
cover does not exist.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import pathlib
import subprocess
import time

from construction_q25 import instance, overlap_cost, rotate
from equality_868_path_sat import exact_cardinality
from exact_path_sat import CNFWriter, exactly_one
from q26_exact_cover_cpsat import exact_covers, canonical_cover_representatives


def sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def route_graph(data, covers, cover_index):
    states, state_id, _, fmap, blocks, _, _ = data
    selected = sorted(
        state for block in covers[cover_index] for state in blocks[block]
    )
    arcs = []
    for source_index, source in enumerate(selected):
        endpoint = rotate(states[source], 5)
        for target_index, target in enumerate(selected):
            if source_index == target_index:
                continue
            if target == fmap[source]:
                kind = 2
            elif overlap_cost(endpoint, states[target]) == 3:
                kind = 3
            else:
                continue
            arcs.append((source_index, target_index, kind))
    assert sum(kind == 2 for _, _, kind in arcs) == 120
    assert all(kind in (2, 3) for _, _, kind in arcs)
    selected_index = {state: index for index, state in enumerate(selected)}
    actions = []
    for labels in itertools.permutations("123456"):
        translation = str.maketrans("123456", "".join(labels))
        image = [state_id[states[state].translate(translation)]
                 for state in selected]
        if set(image) == set(selected):
            actions.append(tuple(selected_index[state] for state in image))
    assert actions
    arc_kind = {(source, target): kind for source, target, kind in arcs}
    for action in actions:
        assert all(
            arc_kind[action[source], action[target]] == kind
            for source, target, kind in arcs
        )
    selected_index = {state: index for index, state in enumerate(selected)}
    groups = []
    for block in covers[cover_index]:
        group = tuple(sorted(selected_index[state] for state in blocks[block]))
        assert len(group) == 5
        groups.append(group)
    assert len(groups) == 24
    return selected, tuple(arcs), tuple(actions), tuple(groups)


def short_cycles(arcs, maximum_length):
    adjacency = [[] for _ in range(120)]
    for edge_index, (source, target, _) in enumerate(arcs):
        adjacency[source].append((target, edge_index))
    result = set()

    def visit(root, vertex, vertices, edges):
        if len(edges) >= maximum_length:
            return
        for target, edge in adjacency[vertex]:
            if target == root and len(edges) + 1 >= 2:
                result.add(tuple(sorted(edges + (edge,))))
            elif target > root and target not in vertices:
                visit(root, target, vertices | {target}, edges + (edge,))

    for root in range(120):
        visit(root, root, {root}, ())
    return result


def generate(path, q, arcs, groups, cuts, subsets, fixed_start=None):
    paths = 29 - q
    cost3 = q - paths
    writer = CNFWriter(path)
    writer.comment(
        f"normalized m=0 capped frontier q={q} paths={paths} cost3={cost3}"
    )
    starts = writer.new_vars(120)
    ends = writer.new_vars(120)
    exact_cardinality(writer, starts, paths)
    exact_cardinality(writer, ends, paths)
    if fixed_start is not None:
        writer.clause([starts[fixed_start]])
    outgoing = [[] for _ in range(120)]
    incoming = [[] for _ in range(120)]
    edge_vars = []
    cost3_vars = []
    cost2_by_source = {}
    for source, target, kind in arcs:
        edge = writer.new_var()
        edge_vars.append(edge)
        outgoing[source].append(edge)
        incoming[target].append(edge)
        if kind == 3:
            cost3_vars.append(edge)
        else:
            assert source not in cost2_by_source
            cost2_by_source[source] = edge
    for vertex in range(120):
        exactly_one(writer, [ends[vertex]] + outgoing[vertex])
        exactly_one(writer, [starts[vertex]] + incoming[vertex])
    exact_cardinality(writer, cost3_vars, cost3)

    # State explicitly the small b-unit surplus over the one forced break in
    # each of the 24 directed F five-cycles.  This is redundant with the
    # degree/cardinality equations and the five-cycle cuts, but exposes the
    # strongest local propagation without changing the solution set.
    breaks = writer.new_vars(120)
    for vertex in range(120):
        cost2 = cost2_by_source[vertex]
        writer.clause([breaks[vertex], cost2])
        writer.clause([-breaks[vertex], -cost2])
    free = writer.new_vars(120)
    for group in groups:
        exactly_one(writer, (free[vertex] for vertex in group))
        for position, vertex in enumerate(group):
            writer.clause([-free[vertex], breaks[vertex]])
            for earlier in group[:position]:
                writer.clause([-free[vertex], -breaks[earlier]])
    extra = writer.new_vars(120)
    for vertex in range(120):
        writer.clause([-extra[vertex], breaks[vertex]])
        writer.clause([-extra[vertex], -free[vertex]])
        writer.clause([-breaks[vertex], free[vertex], extra[vertex]])
    exact_cardinality(writer, extra, q - 24)
    for cut in cuts:
        writer.clause([-edge_vars[edge] for edge in cut])
    for subset in subsets:
        inside = set(subset)
        outgoing_cut = [ends[vertex] for vertex in subset]
        incoming_cut = [starts[vertex] for vertex in subset]
        for edge, (source, target, _) in zip(edge_vars, arcs):
            if source in inside and target not in inside:
                outgoing_cut.append(edge)
            if source not in inside and target in inside:
                incoming_cut.append(edge)
        writer.clause(outgoing_cut)
        writer.clause(incoming_cut)
    writer.close()
    return starts, ends, edge_vars, writer.variables, writer.clauses


def parse_positive(output):
    positive = set()
    for line in output.splitlines():
        if not line.startswith("v "):
            continue
        for token in line.split()[1:]:
            literal = int(token)
            if literal > 0:
                positive.add(literal)
    return positive


def model_cycles(arcs, edge_vars, positive):
    successor = {}
    selected_edge = {}
    for edge_index, ((source, target, _), variable) in enumerate(
            zip(arcs, edge_vars)):
        if variable in positive:
            assert source not in successor
            successor[source] = target
            selected_edge[source] = edge_index
    done = set()
    result = []
    for root in range(120):
        if root in done:
            continue
        path = []
        position = {}
        vertex = root
        while vertex in successor and vertex not in done and vertex not in position:
            position[vertex] = len(path)
            path.append(vertex)
            vertex = successor[vertex]
        if vertex in position:
            cycle_vertices = path[position[vertex]:]
            result.append((
                tuple(sorted(selected_edge[source] for source in cycle_vertices)),
                tuple(sorted(cycle_vertices)),
            ))
        done.update(path)
    return result


def audit_cycles(arcs, cuts):
    for cut in cuts:
        chosen = [arcs[edge] for edge in cut]
        tails = {source for source, _, _ in chosen}
        heads = {target for _, target, _ in chosen}
        if len(tails) != len(cut) or tails != heads:
            raise ValueError("cut is not a directed simple cycle")
        successor = {source: target for source, target, _ in chosen}
        root = min(tails)
        visited = set()
        vertex = root
        while vertex not in visited:
            visited.add(vertex)
            vertex = successor[vertex]
        if vertex != root or visited != tails:
            raise ValueError("cut is a disconnected cycle union")


def audit_subsets(subsets):
    for subset in subsets:
        if not subset or len(subset) >= 120 or len(set(subset)) != len(subset):
            raise ValueError("bad subtour vertex subset")
        if any(vertex not in range(120) for vertex in subset):
            raise ValueError("subtour vertex out of range")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", required=True)
    parser.add_argument("--cover", type=int, required=True, choices=range(29))
    parser.add_argument("--q", type=int, required=True, choices=range(24, 29))
    parser.add_argument("--seed-length", type=int, default=8)
    parser.add_argument("--seed-block-unions", type=int, default=4)
    parser.add_argument("--seconds", type=int, default=0)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--proof", action="store_true")
    args = parser.parse_args()

    work = pathlib.Path(args.work)
    work.mkdir(parents=True, exist_ok=True)
    data = instance()
    covers = canonical_cover_representatives(exact_covers(data[2], data[4]), data)
    assert len(covers) == 29
    selected, arcs, actions, groups = route_graph(data, covers, args.cover)
    orbit_zero = {action[0] for action in actions}
    fixed_start = 0 if len(orbit_zero) == 120 else None
    cuts = short_cycles(arcs, args.seed_length)
    subsets = set()
    maximum_union = min(args.seed_block_unions, len(groups) - 1)
    for size in range(1, maximum_union + 1):
        for choice in itertools.combinations(groups, size):
            subsets.add(tuple(sorted(itertools.chain.from_iterable(choice))))
    records = []
    cnf = work / "instance.cnf"
    for round_number in range(10000):
        audit_cycles(arcs, cuts)
        audit_subsets(subsets)
        starts, ends, edge_vars, variables, clauses = generate(
            cnf, args.q, arcs, groups, sorted(cuts), sorted(subsets),
            fixed_start=fixed_start,
        )
        command = [args.solver, "--quiet"]
        if args.seconds:
            command += ["-t", str(args.seconds)]
        command.append(str(cnf))
        before = time.monotonic()
        result = subprocess.run(command, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        record = {
            "round": round_number,
            "cover": args.cover,
            "q": args.q,
            "cuts": len(cuts),
            "subsets": len(subsets),
            "variables": variables,
            "clauses": clauses,
            "solver_exit": result.returncode,
            "seconds": round(time.monotonic() - before, 6),
        }
        if result.returncode == 20:
            records.append(record)
            break
        if result.returncode != 10:
            records.append(record)
            print(json.dumps(record, sort_keys=True), flush=True)
            return 2
        positive = parse_positive(result.stdout)
        cycles = model_cycles(arcs, edge_vars, positive)
        old_count = len(subsets)
        components = [set(vertices) for _, vertices in cycles]
        for size in range(1, min(2, len(components)) + 1):
            for choice in itertools.combinations(components, size):
                base = set().union(*choice)
                for action in actions:
                    subset = tuple(sorted(action[vertex] for vertex in base))
                    if len(subset) < 120:
                        subsets.add(subset)
        record["new_subsets"] = len(subsets) - old_count
        record["cycle_lengths"] = sorted(len(vertices)
                                         for _, vertices in cycles)
        records.append(record)
        print(json.dumps(record, sort_keys=True), flush=True)
        if not cycles:
            print("SAT_ACYCLIC_COUNTEREXAMPLE")
            return 1
    else:
        return 2

    audit_cycles(arcs, cuts)
    audit_subsets(subsets)
    payload = {
        "format": "m0-capped-frontier-cycle-cuts-v1",
        "cover": args.cover,
        "q": args.q,
        "selected_states": list(selected),
        "cover_automorphisms": len(actions),
        "fixed_start": fixed_start,
        "cuts": [list(cut) for cut in sorted(cuts)],
        "subsets": [list(subset) for subset in sorted(subsets)],
        "rounds": records,
        "cnf_sha256": sha256(cnf),
    }
    (work / "certificate.json").write_text(
        json.dumps(payload, sort_keys=True) + "\n"
    )
    print(json.dumps(records[-1], sort_keys=True), flush=True)
    print("CNF_SHA256", payload["cnf_sha256"], flush=True)
    if args.proof:
        proof = work / "final.lrat"
        command = [args.solver, "--unsat", "--quiet", "--lrat",
                   "--no-binary", "--checkproof=2", str(cnf), str(proof)]
        result = subprocess.run(command, check=False)
        print("PROOF_EXIT", result.returncode, "PROOF_BYTES", proof.stat().st_size,
              "PROOF_SHA256", sha256(proof), flush=True)
        return 0 if result.returncode == 20 else 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
