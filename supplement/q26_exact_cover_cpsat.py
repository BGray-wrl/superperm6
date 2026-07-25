#!/usr/bin/env python3
"""Search q=26,m=0: split two extra F-chain breaks in an exact 24-block cover."""

from __future__ import annotations

import argparse
import itertools
from collections import defaultdict

from ortools.sat.python import cp_model

from construction_q25 import instance, overlap_cost, rotate


class Covers(cp_model.CpSolverSolutionCallback):
    def __init__(self, variables):
        super().__init__()
        self.variables = variables
        self.solutions = []

    def on_solution_callback(self):
        self.solutions.append(
            tuple(i for i, variable in enumerate(self.variables) if self.value(variable))
        )


def exact_covers(state_class, blocks):
    model = cp_model.CpModel()
    chosen = [model.new_bool_var(f"b_{i}") for i in range(144)]
    for class_id in range(120):
        model.add(
            sum(
                chosen[b]
                for b, cycle in enumerate(blocks)
                if class_id in {state_class[state] for state in cycle}
            )
            == 1
        )
    solver = cp_model.CpSolver()
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_search_workers = 1
    callback = Covers(chosen)
    solver.solve(model, callback)
    return sorted(set(callback.solutions))


def canonical_cover_representatives(covers, data):
    states, state_id, _, _, blocks, _, _ = data
    block_of_state = [0] * 720
    for block, cycle in enumerate(blocks):
        for state in cycle:
            block_of_state[state] = block
    action = []
    for labels in itertools.permutations("123456"):
        translation = str.maketrans("123456", "".join(labels))
        action.append(
            [
                block_of_state[
                    state_id[states[blocks[block][0]].translate(translation)]
                ]
                for block in range(144)
            ]
        )
    return sorted(
        {
            min(tuple(sorted(mapping[block] for block in cover)) for mapping in action)
            for cover in covers
        }
    )


def solve_cover(cover, data, seconds, workers, seed):
    states, _, state_class, _, blocks, _, _ = data
    candidates = []
    for block in cover:
        cycle = blocks[block]
        for start in range(5):
            for length in range(1, 6):
                sequence = tuple(cycle[(start + step) % 5] for step in range(length))
                candidates.append(
                    {
                        "block": block,
                        "states": sequence,
                        "classes": frozenset(state_class[state] for state in sequence),
                    }
                )
    count = len(candidates)
    assert count == 600
    model = cp_model.CpModel()
    loops = [model.new_bool_var(f"skip_{i}") for i in range(count)]
    selected = [1 - loop for loop in loops]
    dummy = count
    arcs = [(i, i, loops[i]) for i in range(count)]
    start_edges = []
    end_edges = []
    real_edges = []
    for i, candidate in enumerate(candidates):
        start = model.new_bool_var(f"start_{i}")
        end = model.new_bool_var(f"end_{i}")
        start_edges.append(start)
        end_edges.append(end)
        arcs.append((dummy, i, start))
        arcs.append((i, dummy, end))
        endpoint = rotate(states[candidate["states"][-1]], 5)
        for j, target in enumerate(candidates):
            if i == j or candidate["classes"] & target["classes"]:
                continue
            cost = overlap_cost(endpoint, states[target["states"][0]])
            if cost not in (3, 4):
                continue
            edge = model.new_bool_var(f"e_{i}_{j}")
            arcs.append((i, j, edge))
            real_edges.append((i, j, edge, cost))
    model.add_circuit(arcs)
    model.add(sum(selected) == 26)
    for class_id in range(120):
        model.add(
            sum(selected[i] for i, c in enumerate(candidates) if class_id in c["classes"])
            == 1
        )
    # eta=3 in the max-edge-four profile.
    model.add(sum(edge for _, _, edge, cost in real_edges if cost == 4) == 3)
    model.add(sum(edge for _, _, edge, cost in real_edges if cost == 3) == 22)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = seed
    status = solver.solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, solver.status_name(status), len(real_edges)
    successor = {}
    first = None
    for i, edge in enumerate(start_edges):
        if solver.boolean_value(edge):
            first = i
    for i, j, edge, _ in real_edges:
        if solver.boolean_value(edge):
            successor[i] = j
    for i, edge in enumerate(end_edges):
        if solver.boolean_value(edge):
            successor[i] = dummy
    path = []
    node = first
    while node != dummy:
        path.append(candidates[node])
        node = successor[node]
    return path, solver.status_name(status), len(real_edges)


def emit(path, data):
    states, state_id, state_class, _, _, _, _ = data
    class_states = [state for chain in path for state in chain["states"]]
    assert len(class_states) == 120 and len({state_class[s] for s in class_states}) == 120
    route = [
        state_id[rotate(states[state], rotation)]
        for state in class_states
        for rotation in range(6)
    ]
    word = states[route[0]]
    for a, b in zip(route, route[1:]):
        cost = overlap_cost(states[a], states[b])
        word += states[b][6 - cost :]
    covered = {
        word[i : i + 6]
        for i in range(len(word) - 5)
        if len(set(word[i : i + 6])) == 6
    }
    print("LENGTH", len(word))
    print("COVERED", len(covered))
    print("CHAINS", " | ".join(",".join(states[s] for s in c["states"]) for c in path))
    print("WORD", word)
    assert len(word) == 872 and len(covered) == 720


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=float, default=20.0, help="per cover")
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int, default=1000)
    args = parser.parse_args()
    data = instance()
    covers = exact_covers(data[2], data[4])
    raw_count = len(covers)
    covers = canonical_cover_representatives(covers, data)
    print("EXACT_COVERS", raw_count, "S6_ORBITS", len(covers), flush=True)
    for index, cover in enumerate(covers[args.start : args.stop], args.start):
        path, status, arcs = solve_cover(
            cover, data, args.seconds, args.workers, 26000 + index
        )
        print("COVER", index, status, "ARCS", arcs, flush=True)
        if path is not None:
            emit(path, data)
            return
    print("NO_SOLUTION")


if __name__ == "__main__":
    main()
