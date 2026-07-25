#!/usr/bin/env python3
"""Construct a length-872 superpermutation on six symbols from scratch.

The search has three deterministic stages:

1. enumerate every exact cover of the 120 cyclic classes by 24 F-orbits and
   quotient the covers by relabelling the six symbols;
2. extend each canonical cover, in lexicographic order, by five F-orbits while
   keeping the block/class incidence graph a forest; and
3. order and phase the cycles of T = F o A so consecutive cycles have an
   exact three-symbol overlap.

No witness word, seed derived from a witness, or other repository file is read.
The only non-standard dependency is OR-Tools, used to enumerate exact covers.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

from ortools.sat.python import cp_model


ALPHABET = "123456"


def rotate(word: str, amount: int) -> str:
    """Rotate a six-letter word to the left."""

    amount %= len(word)
    return word[amount:] + word[:amount]


def overlap_cost(left: str, right: str) -> int:
    """Number of new symbols needed to append ``right`` after ``left``."""

    for overlap in range(5, 0, -1):
        if left[-overlap:] == right[:overlap]:
            return 6 - overlap
    return 6


def canonical_rotation(word: str) -> str:
    return min(rotate(word, amount) for amount in range(6))


@dataclass(frozen=True)
class Instance:
    states: tuple[str, ...]
    state_id: dict[str, int]
    state_class: tuple[int, ...]
    rotation: tuple[int, ...]
    insertion: tuple[int, ...]
    blocks: tuple[tuple[int, ...], ...]
    block_classes: tuple[tuple[int, ...], ...]


def build_instance() -> Instance:
    """Build S_6, its cyclic classes, and the 144 five-cycles of F."""

    states = tuple("".join(p) for p in itertools.permutations(ALPHABET))
    state_id = {state: index for index, state in enumerate(states)}

    class_representatives = sorted({canonical_rotation(state) for state in states})
    class_id = {representative: index for index, representative in enumerate(class_representatives)}
    state_class = tuple(class_id[canonical_rotation(state)] for state in states)

    rotation = tuple(state_id[rotate(state, 1)] for state in states)
    # F(abcdef) = bcdeaf.  This is a cost-two move.
    insertion = tuple(state_id[state[1:5] + state[0] + state[5]] for state in states)

    unseen = set(range(len(states)))
    blocks: list[tuple[int, ...]] = []
    for start in range(len(states)):
        if start not in unseen:
            continue
        cycle: list[int] = []
        state = start
        while state in unseen:
            unseen.remove(state)
            cycle.append(state)
            state = insertion[state]
        assert state == start and len(cycle) == 5
        blocks.append(tuple(cycle))

    block_classes = tuple(tuple(state_class[state] for state in block) for block in blocks)
    assert len(states) == 720
    assert len(class_representatives) == 120
    assert len(blocks) == 144
    assert all(len(set(classes)) == 5 for classes in block_classes)
    return Instance(
        states,
        state_id,
        state_class,
        rotation,
        insertion,
        tuple(blocks),
        block_classes,
    )


class CoverCollector(cp_model.CpSolverSolutionCallback):
    def __init__(self, variables: list[cp_model.IntVar]) -> None:
        super().__init__()
        self.variables = variables
        self.covers: list[tuple[int, ...]] = []

    def on_solution_callback(self) -> None:
        self.covers.append(
            tuple(index for index, variable in enumerate(self.variables) if self.value(variable))
        )


def enumerate_exact_covers(instance: Instance) -> list[tuple[int, ...]]:
    """Enumerate all 24-block exact covers of the 120 cyclic classes."""

    model = cp_model.CpModel()
    chosen = [model.new_bool_var(f"block_{block}") for block in range(144)]
    class_blocks: list[list[int]] = [[] for _ in range(120)]
    for block, classes in enumerate(instance.block_classes):
        for class_id in classes:
            class_blocks[class_id].append(block)
    for incident in class_blocks:
        model.add(sum(chosen[block] for block in incident) == 1)

    solver = cp_model.CpSolver()
    solver.parameters.enumerate_all_solutions = True
    solver.parameters.num_search_workers = 1
    collector = CoverCollector(chosen)
    status = solver.solve(model, collector)
    assert status == cp_model.OPTIMAL
    covers = sorted(set(collector.covers))
    assert all(len(cover) == 24 for cover in covers)
    return covers


def canonical_cover_representatives(
    covers: list[tuple[int, ...]], instance: Instance
) -> list[tuple[int, ...]]:
    """Return one lexicographically least cover from each S_6 orbit."""

    block_of_state = [0] * 720
    for block, cycle in enumerate(instance.blocks):
        for state in cycle:
            block_of_state[state] = block

    actions: list[tuple[int, ...]] = []
    for relabelled in itertools.permutations(ALPHABET):
        translation = str.maketrans(ALPHABET, "".join(relabelled))
        actions.append(
            tuple(
                block_of_state[
                    instance.state_id[instance.states[instance.blocks[block][0]].translate(translation)]
                ]
                for block in range(144)
            )
        )

    representatives = {
        min(tuple(sorted(action[block] for block in cover)) for action in actions)
        for cover in covers
    }
    return sorted(representatives)


class RollbackDisjointSet:
    """Union-find without path compression, so a DFS branch can be undone."""

    def __init__(self, size: int) -> None:
        self.parent = list(range(size))
        self.weight = [1] * size
        self.history: list[tuple[int, int]] = []

    def find(self, item: int) -> int:
        while self.parent[item] != item:
            item = self.parent[item]
        return item

    def snapshot(self) -> int:
        return len(self.history)

    def union(self, left: int, right: int) -> bool:
        left = self.find(left)
        right = self.find(right)
        if left == right:
            return False
        if self.weight[left] < self.weight[right]:
            left, right = right, left
        self.history.append((right, self.weight[left]))
        self.parent[right] = left
        self.weight[left] += self.weight[right]
        return True

    def rollback(self, snapshot: int) -> None:
        while len(self.history) > snapshot:
            child, old_parent_weight = self.history.pop()
            parent = self.parent[child]
            self.weight[parent] = old_parent_weight
            self.parent[child] = child

    def component_count(self) -> int:
        return len({self.find(item) for item in range(len(self.parent))})


@dataclass(frozen=True)
class PhaseOption:
    entry: str
    exit: str
    selected_states: tuple[int, ...]
    phase: int
    entry_state: int
    exit_state: int


@dataclass(frozen=True)
class RouteResult:
    selected_blocks: tuple[int, ...]
    class_multiplicities: tuple[tuple[int, int], ...]
    incidence_components: int
    cycle_lengths: tuple[int, ...]
    cycle_order: tuple[int, ...]
    phases: tuple[int, ...]
    route: tuple[int, ...]
    histogram: tuple[tuple[int, int], ...]
    word: str


def selected_successor(
    state: int, selected: set[int], rotation: tuple[int, ...]
) -> int:
    """The next selected orientation in the state's cyclic class."""

    successor = rotation[state]
    for _ in range(6):
        if successor in selected:
            return successor
        successor = rotation[successor]
    raise AssertionError("a selected cyclic class has no selected successor")


def try_route(selected_blocks: tuple[int, ...], instance: Instance) -> RouteResult | None:
    """Try all lexicographic T-cycle orders and phases for one forest extension."""

    selected_states = tuple(
        sorted(state for block in selected_blocks for state in instance.blocks[block])
    )
    if len(selected_states) != 145 or len(set(selected_states)) != 145:
        return None
    selected = set(selected_states)
    class_counts = Counter(instance.state_class[state] for state in selected_states)
    class_multiplicities = Counter(class_counts.values())
    if class_multiplicities != Counter({1: 95, 2: 25}):
        return None
    advance = {
        state: selected_successor(state, selected, instance.rotation) for state in selected_states
    }
    transition = {
        state: instance.insertion[advance[state]] for state in selected_states
    }
    if set(transition.values()) != selected:
        return None

    unseen = set(selected_states)
    cycles: list[tuple[int, ...]] = []
    # The first unseen state is the least state ID in its cycle.
    for start in selected_states:
        if start not in unseen:
            continue
        cycle: list[int] = []
        state = start
        while state in unseen:
            unseen.remove(state)
            cycle.append(state)
            state = transition[state]
        if state != start:
            return None
        cycles.append(tuple(cycle))

    options: list[list[PhaseOption]] = []
    for cycle in cycles:
        cycle_options: list[PhaseOption] = []
        for phase in range(len(cycle)):
            sequence = cycle[phase:] + cycle[:phase]
            final_selected = sequence[-1]
            # The final run ends one R-step before A(final_selected).
            endpoint = final_selected
            while instance.rotation[endpoint] != advance[final_selected]:
                endpoint = instance.rotation[endpoint]
            cycle_options.append(
                PhaseOption(
                    instance.states[sequence[0]][:3],
                    instance.states[endpoint][-3:],
                    sequence,
                    phase,
                    sequence[0],
                    endpoint,
                )
            )
        options.append(cycle_options)

    chosen_order: tuple[int, ...] | None = None
    chosen_options: tuple[PhaseOption, ...] | None = None

    def choose_phases(
        order: tuple[int, ...], position: int, partial: list[PhaseOption]
    ) -> tuple[PhaseOption, ...] | None:
        if position == len(order):
            return tuple(partial)
        cycle = order[position]
        for option in options[cycle]:
            if partial:
                previous = partial[-1]
                if previous.exit != option.entry:
                    continue
                if (
                    overlap_cost(
                        instance.states[previous.exit_state],
                        instance.states[option.entry_state],
                    )
                    != 3
                ):
                    continue
            answer = choose_phases(order, position + 1, partial + [option])
            if answer is not None:
                return answer
        return None

    for order in itertools.permutations(range(len(cycles))):
        answer = choose_phases(order, 0, [])
        if answer is not None:
            chosen_order = order
            chosen_options = answer
            break
    if chosen_options is None or chosen_order is None:
        return None

    selected_order = tuple(
        state for option in chosen_options for state in option.selected_states
    )
    assert len(selected_order) == 145 and set(selected_order) == selected

    route: list[int] = []
    for state in selected_order:
        position = state
        while True:
            route.append(position)
            position = instance.rotation[position]
            if position == advance[state]:
                break
    if len(route) != 720 or len(set(route)) != 720:
        return None

    costs: list[int] = []
    word = instance.states[route[0]]
    for left, right in zip(route, route[1:]):
        cost = overlap_cost(instance.states[left], instance.states[right])
        costs.append(cost)
        word += instance.states[right][6 - cost :]

    histogram = Counter(costs)
    covered = {
        word[index : index + 6]
        for index in range(len(word) - 5)
        if len(set(word[index : index + 6])) == 6
    }
    if len(word) != 872 or covered != set(instance.states):
        return None
    return RouteResult(
        selected_blocks,
        tuple(sorted(class_multiplicities.items())),
        4,
        tuple(len(cycle) for cycle in cycles),
        chosen_order,
        tuple(option.phase for option in chosen_options),
        tuple(route),
        tuple(sorted(histogram.items())),
        word,
    )


@dataclass
class ExtensionStatistics:
    nodes: list[int]
    leaves: int = 0


def search_forest_extension(
    cover: tuple[int, ...], instance: Instance
) -> tuple[RouteResult | None, ExtensionStatistics]:
    """Lexicographically add five block vertices without creating a cycle."""

    disjoint_set = RollbackDisjointSet(120)
    for block in cover:
        classes = instance.block_classes[block]
        for class_id in classes[1:]:
            assert disjoint_set.union(classes[0], class_id)
    assert disjoint_set.component_count() == 24

    cover_set = set(cover)
    statistics = ExtensionStatistics([0] * 6)

    def visit(first_block: int, additions: list[int]) -> RouteResult | None:
        statistics.nodes[len(additions)] += 1
        if len(additions) == 5:
            statistics.leaves += 1
            assert disjoint_set.component_count() == 4
            return try_route(cover + tuple(additions), instance)

        for block in range(first_block, len(instance.blocks)):
            if block in cover_set:
                continue
            roots = [disjoint_set.find(class_id) for class_id in instance.block_classes[block]]
            if len(set(roots)) != 5:
                continue
            snapshot = disjoint_set.snapshot()
            classes = instance.block_classes[block]
            for class_id in classes[1:]:
                assert disjoint_set.union(classes[0], class_id)
            result = visit(block + 1, additions + [block])
            if result is not None:
                return result
            disjoint_set.rollback(snapshot)
        return None

    return visit(0, []), statistics


def construct() -> tuple[RouteResult, list[tuple[int, ExtensionStatistics]]]:
    instance = build_instance()
    exact_covers = enumerate_exact_covers(instance)
    canonical_covers = canonical_cover_representatives(exact_covers, instance)
    print(
        "EXACT_COVERS",
        len(exact_covers),
        "S6_ORBITS",
        len(canonical_covers),
        flush=True,
    )
    assert len(exact_covers) == 10068
    assert len(canonical_covers) == 29

    audit: list[tuple[int, ExtensionStatistics]] = []
    for cover_index, cover in enumerate(canonical_covers):
        result, statistics = search_forest_extension(cover, instance)
        audit.append((cover_index, statistics))
        print(
            "COVER",
            cover_index,
            "NODES",
            ",".join(map(str, statistics.nodes)),
            "FOREST_LEAVES",
            statistics.leaves,
            "ROUTE",
            "YES" if result is not None else "NO",
            flush=True,
        )
        if result is not None:
            # These checks pin the deterministic search result without using it
            # to guide any branch of the search.
            assert cover_index == 5
            assert cover == (
                0,
                2,
                6,
                8,
                12,
                14,
                24,
                26,
                30,
                32,
                38,
                49,
                52,
                54,
                56,
                62,
                66,
                75,
                77,
                80,
                86,
                91,
                108,
                115,
            )
            assert result.selected_blocks == cover + (37, 69, 96, 131, 133)
            return result, audit
    raise AssertionError("no length-872 route found")


def main() -> None:
    if sys.flags.optimize:
        raise SystemExit(
            "construction audit requires Python assertions; rerun without "
            "-O/PYTHONOPTIMIZE"
        )
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--output",
        type=Path,
        help="optionally write the constructed word (plus a newline) to this path",
    )
    arguments = parser.parse_args()

    result, _ = construct()
    assert sorted(result.cycle_lengths) == [5, 5, 5, 130]
    assert dict(result.class_multiplicities) == {1: 95, 2: 25}
    assert result.incidence_components == 4
    assert dict(result.histogram) == {1: 575, 2: 141, 3: 3}
    assert len(result.word) == 872

    if arguments.output is not None:
        arguments.output.write_text(result.word + "\n", encoding="ascii")
    print("SELECTED_BLOCKS", ",".join(map(str, result.selected_blocks)))
    print("SELECTED_STATES", 145)
    print("CLASS_MULTIPLICITIES", dict(result.class_multiplicities))
    print("INCIDENCE_FOREST_COMPONENTS", result.incidence_components)
    print("T_CYCLE_LENGTHS", ",".join(map(str, result.cycle_lengths)))
    print("T_CYCLE_ORDER", ",".join(map(str, result.cycle_order)))
    print("T_CYCLE_PHASES", ",".join(map(str, result.phases)))
    print("ROUTE_STATES", len(result.route), "UNIQUE", len(set(result.route)))
    print("EDGE_HISTOGRAM", dict(result.histogram))
    print("WORD_LENGTH", len(result.word))
    print("WORD_SHA256", hashlib.sha256(result.word.encode("ascii")).hexdigest())
    print("WORD", result.word)
    print("CONSTRUCT_872_CLEAN_OK")


if __name__ == "__main__":
    main()
