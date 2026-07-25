#!/usr/bin/env python3
"""Finite audit for the global m=0 frontier coarsening proof."""

from __future__ import annotations

import itertools

from construction_q25 import instance, overlap_cost, rotate
from m0_capped_frontier_cut import route_graph
from q26_exact_cover_cpsat import exact_covers, canonical_cover_representatives


def interval_macroedge(states, blocks, block, phase, length):
    orbit = blocks[block]
    first = orbit[phase % 5]
    last = orbit[(phase + length - 1) % 5]
    alpha = states[first][:3]
    beta = rotate(states[last], 5)[-3:]
    return alpha, beta


def audit_outer_endpoints(data):
    states, _, _, _, blocks, _, _ = data
    checked = 0
    for block in range(144):
        for phase in range(5):
            for left_length in range(1, 5):
                for right_length in range(1, 6 - left_length):
                    left = interval_macroedge(
                        states, blocks, block, phase, left_length
                    )
                    right = interval_macroedge(
                        states, blocks, block,
                        phase + left_length, right_length
                    )
                    union = interval_macroedge(
                        states, blocks, block, phase,
                        left_length + right_length
                    )
                    assert union == (left[0], right[1])
                    checked += 1
    return checked


def audit_safe_adjacent_pair():
    """Exhaust every relative trail order on two through five intervals."""

    arrangements = 0
    for count in range(2, 6):
        for order in itertools.permutations(range(count)):
            # A separator after position i starts a new nonempty trail.
            for separators in range(1 << (count - 1)):
                trail = {}
                position = {}
                trail_name = 0
                position_in_trail = 0
                for index, edge in enumerate(order):
                    trail[edge] = trail_name
                    position[edge] = position_in_trail
                    if index < count - 1 and separators >> index & 1:
                        trail_name += 1
                        position_in_trail = 0
                    else:
                        position_in_trail += 1
                safe = False
                for edge in range(count):
                    following = (edge + 1) % count
                    if (trail[edge] != trail[following]
                            or position[edge] < position[following]):
                        safe = True
                        break
                assert safe, (count, order, separators)
                arrangements += 1
    return arrangements


def block_actions(data):
    states, state_id, _, _, blocks, _, _ = data
    block_of = {
        state: block for block, orbit in enumerate(blocks) for state in orbit
    }
    actions = []
    for labels in itertools.permutations("123456"):
        translation = str.maketrans("123456", "".join(labels))
        actions.append(tuple(
            block_of[state_id[states[blocks[block][0]].translate(translation)]]
            for block in range(144)
        ))
    return actions


def audit_covers_and_routes(data):
    states, _, state_class, fmap, blocks, _, _ = data
    raw = exact_covers(state_class, blocks)
    covers = canonical_cover_representatives(raw, data)
    assert len(raw) == 10068
    assert len(covers) == 29

    raw_set = set(raw)
    alphabet_actions = block_actions(data)
    orbit_union = set()
    for cover in covers:
        assert len(cover) == 24
        classes = [state_class[state]
                   for block in cover for state in blocks[block]]
        assert sorted(classes) == list(range(120))
    for cover in covers:
        for action in alphabet_actions:
            orbit_union.add(tuple(sorted(action[block] for block in cover)))
    assert orbit_union == raw_set

    route_count = 0
    action_count = 0
    for cover_index in range(29):
        selected, arcs, actions, groups = route_graph(
            data, covers, cover_index
        )
        assert len(selected) == 120
        assert sum(kind == 2 for _, _, kind in arcs) == 120
        assert 0 < sum(kind == 3 for _, _, kind in arcs) <= 240
        assert len(set(arcs)) == len(arcs)
        index = {state: vertex for vertex, state in enumerate(selected)}

        expected = set()
        for source, state in enumerate(selected):
            endpoint = rotate(states[state], 5)
            for target, target_state in enumerate(selected):
                if source == target:
                    continue
                if target_state == fmap[state]:
                    expected.add((source, target, 2))
                elif overlap_cost(endpoint, states[target_state]) == 3:
                    expected.add((source, target, 3))
        assert set(arcs) == expected

        group_sets = {frozenset(group) for group in groups}
        assert len(group_sets) == 24
        assert set().union(*map(set, group_sets)) == set(range(120))
        cost2 = {source: target for source, target, kind in arcs if kind == 2}
        for group in group_sets:
            assert {cost2[vertex] for vertex in group} == set(group)

        arc_set = set(arcs)
        for action in actions:
            assert sorted(action) == list(range(120))
            assert {
                (action[source], action[target], kind)
                for source, target, kind in arcs
            } == arc_set
            assert {frozenset(action[v] for v in group)
                    for group in group_sets} == group_sets
        route_count += len(arcs)
        action_count += len(actions)

    for q in range(24, 29):
        paths = 29 - q
        breaks = q
        extra_breaks = q - 24
        cost2 = 120 - q
        cost3 = q - paths
        assert paths + extra_breaks == 5
        assert cost2 + cost3 == 120 - paths
        assert breaks == 120 - cost2

    return len(raw), len(covers), route_count, action_count


def main():
    data = instance()
    endpoint_checks = audit_outer_endpoints(data)
    order_checks = audit_safe_adjacent_pair()
    raw, orbits, routes, actions = audit_covers_and_routes(data)
    print(
        "M0_FRONTIER_SURGERY_OK",
        "endpoint_checks", endpoint_checks,
        "trail_orders", order_checks,
        "exact_covers", raw,
        "cover_orbits", orbits,
        "route_arcs", routes,
        "cover_actions", actions,
    )


if __name__ == "__main__":
    main()
