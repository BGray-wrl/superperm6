#!/usr/bin/env python3
"""Targeted q=25 construction search for a length-872 six-superpermutation.

The 120 cyclic classes are traversed in full.  Cost-2 transitions are the
order-five map F(abcdef)=bcdeaf.  The q=25 structural equations say that the
25 F-completion blocks cover every cyclic class once and the five classes of
B*=B(6;12345) one additional time.  We enumerate those tiny exact covers,
then solve the 25-chain connection problem (20 cost-3 plus four cost-4 joins).
"""

from __future__ import annotations

import argparse
import itertools
from collections import Counter
from ortools.sat.python import cp_model


def rotate(s: str, k: int) -> str:
    return s[k:] + s[:k]


def overlap_cost(a: str, b: str) -> int:
    for overlap in range(5, 0, -1):
        if a[-overlap:] == b[:overlap]:
            return 6 - overlap
    return 6


def canonical(s: str) -> str:
    return min(rotate(s, k) for k in range(6))


def instance():
    states = ["".join(p) for p in itertools.permutations("123456")]
    state_id = {s: i for i, s in enumerate(states)}
    classes = sorted({canonical(s) for s in states})
    class_id = {s: i for i, s in enumerate(classes)}
    state_class = [class_id[canonical(s)] for s in states]
    F = [state_id[s[1:5] + s[0] + s[5]] for s in states]
    seen = set()
    blocks = []
    for i in range(720):
        if i in seen:
            continue
        cyc, x = [], i
        while x not in seen:
            seen.add(x)
            cyc.append(x)
            x = F[x]
        assert len(cyc) == 5 and x == i
        blocks.append(cyc)
    bstar = next(b for b, cyc in enumerate(blocks) if state_id["123456"] in cyc)
    bstar_classes = {state_class[s] for s in blocks[bstar]}
    return states, state_id, state_class, F, blocks, bstar, bstar_classes


class CoverCollector(cp_model.CpSolverSolutionCallback):
    def __init__(self, variables, limit):
        super().__init__()
        self.variables = variables
        self.limit = limit
        self.covers = []

    def on_solution_callback(self):
        cover = []
        for b, x in enumerate(self.variables):
            cover.extend([b] * self.value(x))
        self.covers.append(cover)
        if len(self.covers) >= self.limit:
            self.stop_search()


def enumerate_covers(state_class, blocks, bstar_classes, limit, seconds):
    model = cp_model.CpModel()
    x = [model.new_int_var(0, 2, f"x_{b}") for b in range(len(blocks))]
    for c in range(120):
        model.add(
            sum(x[b] for b, cyc in enumerate(blocks)
                if c in {state_class[s] for s in cyc})
            == 1 + (c in bstar_classes)
        )
    model.add(sum(x) == 25)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 1  # all-solutions enumeration requires one
    solver.parameters.random_seed = 872
    collector = CoverCollector(x, limit)
    solver.SearchForAllSolutions(model, collector)
    return collector.covers


def chain_options(occurrence, block, blocks, state_class, bstar_classes):
    cyc = blocks[block]
    options = []
    for start in range(5):
        for length in range(1, 6):
            seq = [cyc[(start + k) % 5] for k in range(length)]
            selected = {state_class[s] for s in seq}
            all_classes = {state_class[s] for s in cyc}
            # The exact-cover equations give all non-B* incidences multiplicity
            # one, so no such incidence may be omitted from its completion block.
            if (all_classes - selected) - bstar_classes:
                continue
            options.append((occurrence, block, start, length, seq[0], seq[-1], selected))
    return options


def solve_cover(cover, data, seconds, seed):
    states, _, state_class, F, blocks, _, bstar_classes = data
    by_occ = [chain_options(o, b, blocks, state_class, bstar_classes)
              for o, b in enumerate(cover)]
    options = [option for group in by_occ for option in group]
    option_group = [[] for _ in cover]
    for i, option in enumerate(options):
        option_group[option[0]].append(i)

    model = cp_model.CpModel()
    loops = [model.new_bool_var(f"skip_{i}") for i in range(len(options))]
    arcs = [(i, i, loops[i]) for i in range(len(options))]
    dummy = len(options)
    starts, ends, real = [], [], []
    for i, oi in enumerate(options):
        a = model.new_bool_var(f"start_{i}")
        b = model.new_bool_var(f"end_{i}")
        starts.append(a); ends.append(b)
        arcs.append((dummy, i, a)); arcs.append((i, dummy, b))
        exit_word = rotate(states[oi[5]], 5)
        for j, oj in enumerate(options):
            if oi[0] == oj[0]:
                continue
            c = overlap_cost(exit_word, states[oj[4]])
            if c not in (3, 4):
                continue
            e = model.new_bool_var(f"e_{i}_{j}")
            arcs.append((i, j, e)); real.append((i, j, e, c))
    model.add_circuit(arcs)
    for group in option_group:
        model.add(sum(1 - loops[i] for i in group) == 1)
    # Selected F-chain states must cover every cyclic class exactly once.
    for c in range(120):
        model.add(sum(1 - loops[i] for i, o in enumerate(options) if c in o[6]) == 1)
    model.add(sum(e for _, _, e, c in real if c == 4) == 4)
    model.add(sum(c * e for _, _, e, c in real) == 76)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 4
    solver.parameters.random_seed = seed
    status = solver.solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None
    successor = {}
    first = None
    for i, a in enumerate(starts):
        if solver.boolean_value(a):
            first = i
    for i, j, e, _ in real:
        if solver.boolean_value(e):
            successor[i] = j
    for i, e in enumerate(ends):
        if solver.boolean_value(e):
            successor[i] = dummy
    path = []
    i = first
    while i != dummy:
        path.append(options[i])
        i = successor[i]
    assert len(path) == 25
    return path


def emit(path, data):
    states, state_id, state_class, F, blocks, _, _ = data
    class_states = []
    for option in path:
        entry, length = option[4], option[3]
        s = entry
        for _ in range(length):
            class_states.append(s)
            s = F[s]
    assert len(class_states) == 120
    assert len({state_class[s] for s in class_states}) == 120
    route = []
    for s in class_states:
        route.extend(state_id[rotate(states[s], k)] for k in range(6))
    word = states[route[0]]
    costs = []
    for a, b in zip(route, route[1:]):
        c = overlap_cost(states[a], states[b])
        costs.append(c)
        word += states[b][6-c:]
    covered = {word[i:i+6] for i in range(len(word)-5)
               if len(set(word[i:i+6])) == 6}
    print("LENGTH", len(word))
    print("COVERED", len(covered))
    print("EDGE_HIST", dict(sorted(Counter(costs).items())))
    print("COMPONENTS", " ".join(f"{states[o[4]]}:{o[3]}" for o in path))
    print("WORD", word)
    assert len(word) == 872 and len(covered) == 720


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--covers", type=int, default=1000)
    ap.add_argument("--cover-seconds", type=float, default=30)
    ap.add_argument("--route-seconds", type=float, default=2)
    args = ap.parse_args()
    data = instance()
    covers = enumerate_covers(data[2], data[4], data[6], args.covers,
                              args.cover_seconds)
    print("BLOCK_COVERS", len(covers), flush=True)
    for k, cover in enumerate(covers):
        if k % 25 == 0:
            print("TRY", k, flush=True)
        path = solve_cover(cover, data, args.route_seconds, 25000 + k)
        if path:
            emit(path, data)
            return
    print("NO_SOLUTION_IN_ENUMERATED_COVERS")


if __name__ == "__main__":
    main()
