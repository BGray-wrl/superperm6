#!/usr/bin/env python3
"""Exact joined-component audit for the sharp m=2 rows r=1 and r=2.

The r=0 sharp-template checker works with one cyclic interval in one F-block.
For r>0 a quotient component can contain several F-blocks.  This program
checks the reduction of every such component to a distinguished ordinary
interval (its *base row*) and keeps the classes and blocks hidden by the
forest joins as an explicit payload.

For r=1 the forced length-four base row cannot be inserted in any of the
three capacity-sharp loop-erased templates.  For r=2 the program enumerates
all base-template covers, then all possible size-two and size-three quotient
components that could supply the missing eight classes and two blocks.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import pathlib

from frontier_m2_r0_templates import TemplateModel, unique_template
from residual_868_split_sat import F, make_instance, rotate


ALL_CLASSES = (1 << 120) - 1


def popcount(value):
    # The proof scripts also run on Python versions predating int.bit_count.
    return bin(value).count("1")


class JoinedModel:
    """Tuple model for exact forest-joined quotient components."""

    def __init__(self, interval_model):
        self.interval_model = interval_model
        self.data = make_instance()
        self.perms = self.data["perms"]
        self.index = self.data["index"]
        self.state_class = self.data["state_class"]
        self.blocks = tuple(
            tuple(block["states"]) for block in self.data["blocks"]
        )
        self.F = tuple(self.index[F(p)] for p in self.perms)
        self.R = tuple(self.index[rotate(p)] for p in self.perms)
        self.candidate_states = []
        self.candidate_class_masks = []

        assert len(self.blocks) == 144
        assert len(interval_model.candidates) == 3600
        for candidate in interval_model.candidates:
            states = tuple(self.index[p] for p in candidate["states"])
            block = candidate["block"]
            assert all(self.data["state_block"][s] == block for s in states)
            assert all(
                self.F[left] == right
                for left, right in zip(states, states[1:])
            )
            class_mask = sum(1 << self.state_class[s] for s in states)
            assert popcount(class_mask) == len(states)
            self.candidate_states.append(states)
            self.candidate_class_masks.append(class_mask)

    def _next_selected_rotation(self, state, selected):
        target = self.R[state]
        while target not in selected:
            target = self.R[target]
        return target

    def expansion(self, base_index, extra_blocks):
        """Return the exact payload record, or None if no component exists.

        ``base_index`` fixes the distinguished interval and therefore fixes
        all holes: they are exactly the complement of that interval in its
        F-block.  Every extra block is hole-free.  This is exhaustive when
        b=0, because all holes of a component form one T-interval, hence one
        F-interval in its distinguished block.
        """

        candidate = self.interval_model.candidates[base_index]
        base_states = self.candidate_states[base_index]
        base_block = candidate["block"]
        extra_blocks = tuple(sorted(extra_blocks))
        if (base_block in extra_blocks
                or len(set(extra_blocks)) != len(extra_blocks)):
            return None
        component_blocks = (base_block,) + extra_blocks
        v = len(component_blocks)
        if v not in (2, 3):
            return None

        length = len(base_states)
        if length not in (3, 4, 5):
            return None
        holes = set(self.blocks[base_block]) - set(base_states)
        if len(holes) != 5 - length:
            return None
        universe = set()
        for block in component_blocks:
            universe.update(self.blocks[block])
        if len(universe) != 5 * v:
            return None
        selected = universe - holes

        by_class = collections.defaultdict(list)
        for state in selected:
            by_class[self.state_class[state]].append(state)
        # A forest component on v blocks uses exactly v-1 transpositions.
        transposition_length = sum(
            len(states) - 1 for states in by_class.values()
        )
        if transposition_length != v - 1:
            return None

        # Build A from its definition: next selected orientation in R-order;
        # holes are fixed.  At the same time construct a minimal-factorization
        # quotient graph and require it to be a tree on these v blocks.
        A = {state: state for state in holes}
        quotient_edges = []
        for states in by_class.values():
            for state in states:
                A[state] = self._next_selected_rotation(state, selected)
            if len(states) > 1:
                anchor = states[0]
                anchor_block = self.data["state_block"][anchor]
                for state in states[1:]:
                    other_block = self.data["state_block"][state]
                    if anchor_block == other_block:
                        return None
                    quotient_edges.append((anchor_block, other_block))
        if len(quotient_edges) != v - 1:
            return None
        adjacency = {block: set() for block in component_blocks}
        for left, right in quotient_edges:
            if left not in adjacency or right not in adjacency:
                return None
            adjacency[left].add(right)
            adjacency[right].add(left)
        reached = {base_block}
        stack = [base_block]
        while stack:
            block = stack.pop()
            for other in adjacency[block] - reached:
                reached.add(other)
                stack.append(other)
        if len(reached) != v:
            return None

        T = {}
        for state in universe:
            target = self.F[A[state]]
            if target not in universe:
                return None
            T[state] = target
        if len(set(T.values())) != len(universe):
            return None
        # a=0 gives exactly one T-cycle in each quotient-tree component.
        order = []
        state = min(universe)
        while state not in order:
            order.append(state)
            state = T[state]
        if state != order[0] or len(order) != len(universe):
            return None

        inverse_T = {target: source for source, target in T.items()}
        if holes:
            # There must be one cyclic run of holes.  The fixed-hole rule
            # then makes it literally the omitted interval of the base block.
            hole_exits = [state for state in holes if T[state] not in holes]
            hole_entries = [state for state in holes
                            if inverse_T[state] not in holes]
            if len(hole_exits) != 1 or len(hole_entries) != 1:
                return None
            chain_start = T[hole_exits[0]]
            first_hole = hole_entries[0]
            last_selected = inverse_T[first_hole]
            if chain_start != base_states[0]:
                return None
        else:
            # A hole-free T-cycle can be cut immediately before the specified
            # base start.  Its predecessor is the last selected run start.
            chain_start = base_states[0]
            last_selected = inverse_T[chain_start]

        alpha = self.perms[chain_start][:3]
        beta = rotate(self.perms[A[last_selected]], 5)[-3:]
        expected_alpha, expected_beta = self.interval_model.labels[base_index]
        if (self.interval_model.triples[expected_alpha] != alpha
                or self.interval_model.triples[expected_beta] != beta):
            return None

        class_mask = sum(1 << state_class for state_class in by_class)
        base_mask = self.candidate_class_masks[base_index]
        if base_mask & class_mask != base_mask:
            return None
        payload_mask = class_mask ^ base_mask
        if popcount(payload_mask) != 4 * (v - 1):
            return None
        block_mask = sum(1 << block for block in component_blocks)
        extra_block_mask = block_mask ^ (1 << base_block)
        multiplicities = tuple(sorted(
            (len(states) for states in by_class.values() if len(states) > 1),
            reverse=True,
        ))
        if v == 2 and multiplicities != (2,):
            return None
        if v == 3 and multiplicities not in ((3,), (2, 2)):
            return None
        return {
            "base": base_index,
            "length": length,
            "vertices": v,
            "payload_mask": payload_mask,
            "extra_block_mask": extra_block_mask,
            "class_mask": class_mask,
            "block_mask": block_mask,
            "multiplicities": multiplicities,
        }


def sharp_templates(model):
    segments = {
        "T2": (3, 2, 3),
        "T1": (3, 3),
        "T0": (4,),
    }
    return {
        name: unique_template(model, shape)
        for name, shape in segments.items()
    }


def sharp_reset_distributions():
    """Recompute the equality cases for four resets and twenty full rows."""

    capacity = (4, 6, 8, 8, 10)
    result = set()
    for distribution in itertools.product(range(5), repeat=3):
        if sum(distribution) != 4:
            continue
        if sum(capacity[value] for value in distribution) < 20:
            continue
        result.add(tuple(sorted(distribution, reverse=True)))
    result = sorted(result, reverse=True)
    assert result == [(2, 2, 0), (2, 1, 1)]
    return [list(row) for row in result]


def audit_r1_loop_obstruction(model, templates):
    """Recheck every possible location of the forced length-four base row."""

    by_template = {}
    checks = 0
    solutions = 0
    for name in ("T2", "T1", "T0"):
        lengths = tuple(
            len(model.candidates[index]["states"])
            for index in templates[name]
        )
        outcomes = []
        for gap in range(len(lengths) + 1):
            augmented = lengths[:gap] + (4,) + lengths[gap:]
            count = len(model.normalized_trails(augmented))
            outcomes.append(count)
            checks += 1
            solutions += count
        by_template[name] = outcomes
    assert checks == 24 and solutions == 0
    return {
        "forced_X_J_F": [4, 1, 20],
        "base_histogram": {"3": 4, "4": 1, "5": 20},
        "sharp_reset_distributions": sharp_reset_distributions(),
        "gap_checks": checks,
        "by_template": by_template,
        "compatible_insertions": solutions,
        "solutions": 0,
    }


def base_covers_r2(model, templates):
    """Enumerate the sharp 24-row skeletons, fixing the first T2 by S6."""

    images = {name: model.images(path) for name, path in templates.items()}
    assert all(len(rows) == 720 for rows in images.values())
    first_path = templates["T2"]
    first_class, first_block = model.masks(first_path)
    raw_records = []
    case_counts = []
    for second_name, third_name in (("T2", "T0"), ("T1", "T1")):
        disjoint_second = 0
        covers = 0
        for second_class, second_block, second_path in images[second_name]:
            if first_class & second_class or first_block & second_block:
                continue
            disjoint_second += 1
            occupied_class = first_class | second_class
            occupied_block = first_block | second_block
            for third_class, third_block, third_path in images[third_name]:
                if (occupied_class & third_class
                        or occupied_block & third_block):
                    continue
                path = first_path + second_path + third_path
                class_mask, block_mask = model.masks(path)
                assert popcount(class_mask) == 112
                assert popcount(block_mask) == 24
                raw_records.append({
                    "case": [second_name, third_name],
                    "path": path,
                    "trails": (first_path, second_path, third_path),
                    "class_mask": class_mask,
                    "block_mask": block_mask,
                })
                covers += 1
        case_counts.append({
            "second": second_name,
            "third": third_name,
            "disjoint_second_images": disjoint_second,
            "normalized_base_covers_before_trail_swap": covers,
        })

    def translated(path, labels):
        result = []
        for candidate_index in path:
            states = model.candidates[candidate_index]["states"]
            image_states = tuple(
                tuple(labels[symbol] for symbol in state) for state in states
            )
            result.append(model.by_states[image_states])
        return tuple(result)

    # Remove the duplicate normalization obtained by choosing either equal-
    # type trail as the designated trail.  The canonical key also audits the
    # complete S6 orbit of every surviving partial cover.
    representatives = {}
    orbit_size_counts = collections.Counter()
    for record in raw_records:
        first, second, third = record["trails"]
        orbit = set()
        for labels in itertools.permutations(range(6)):
            first_image = translated(first, labels)
            second_image = translated(second, labels)
            third_image = translated(third, labels)
            if record["case"] == ["T2", "T0"]:
                key = (tuple(sorted((first_image, second_image))), third_image)
            else:
                key = (first_image, tuple(sorted((second_image, third_image))))
            orbit.add(key)
        assert len(orbit) == 720
        canonical = min(orbit)
        orbit_size_counts[len(orbit)] += 1
        representatives.setdefault(canonical, record)
    records = list(representatives.values())
    assert len(raw_records) == 16 and len(records) == 8
    case_counts[0]["base_cover_orbits_after_trail_swap"] = len(records)
    case_counts[1]["base_cover_orbits_after_trail_swap"] = 0
    return records, case_counts, {
        "normalized_covers_before_trail_swap": len(raw_records),
        "cover_orbits_after_trail_swap": len(records),
        "S6_orbit_size_counts_before_trail_swap": {
            str(size): count for size, count in sorted(orbit_size_counts.items())
        },
    }


def enumerate_v2_mapping(joined, target_bases):
    """Audit all anchored two-block components of lengths 3, 4, and 5."""

    by_length = collections.Counter()
    cached = {base: [] for base in target_bases}
    attempts = 0
    for base_index, states in enumerate(joined.candidate_states):
        length = len(states)
        if length not in (3, 4, 5):
            continue
        base_block = joined.interval_model.candidates[base_index]["block"]
        for other_block in range(144):
            if other_block == base_block:
                continue
            attempts += 1
            record = joined.expansion(base_index, (other_block,))
            if record is None:
                continue
            by_length[length] += 1
            if base_index in cached:
                cached[base_index].append(record)
    return cached, {
        "anchored_attempts": attempts,
        "valid_anchored_components_by_base_length": {
            str(length): by_length[length] for length in (3, 4, 5)
        },
        "valid_anchored_components": sum(by_length.values()),
    }


def enumerate_target_v3(joined, target_bases):
    """Enumerate all size-three components anchored at a needed base row."""

    cached = {base: [] for base in target_bases}
    attempts = 0
    by_length = collections.Counter()
    by_multiplicity = collections.Counter()
    for base_index in sorted(target_bases):
        base_block = joined.interval_model.candidates[base_index]["block"]
        choices = [block for block in range(144) if block != base_block]
        for extras in itertools.combinations(choices, 2):
            attempts += 1
            record = joined.expansion(base_index, extras)
            if record is None:
                continue
            cached[base_index].append(record)
            by_length[record["length"]] += 1
            key = ",".join(str(value) for value in record["multiplicities"])
            by_multiplicity[key] += 1
    return cached, {
        "anchored_attempts": attempts,
        "valid_anchored_components_by_base_length": {
            str(length): by_length[length] for length in (3, 5)
        },
        "valid_anchored_components_by_multiplicity": {
            key: by_multiplicity[key] for key in sorted(by_multiplicity)
        },
        "valid_anchored_components": sum(by_length.values()),
    }


def audit_r2_payload_completions(
        model, joined, templates, v2_by_base, v2_stats):
    covers, case_counts, orbit_stats = base_covers_r2(model, templates)
    target_bases = {index for cover in covers for index in cover["path"]}
    assert target_bases <= set(v2_by_base)
    v3_by_base, v3_stats = enumerate_target_v3(joined, target_bases)

    single_join_checks = 0
    double_join_checks = 0
    single_solutions = 0
    double_solutions = 0
    cover_records = []
    for cover in covers:
        path = cover["path"]
        base_classes = cover["class_mask"]
        base_blocks = cover["block_mask"]
        missing = ALL_CLASSES ^ base_classes
        assert popcount(missing) == 8
        row_class_masks = {
            index: joined.candidate_class_masks[index] for index in path
        }

        eligible_v2 = []
        eligible_v3 = []
        for position, base_index in enumerate(path):
            own_block = 1 << model.candidates[base_index]["block"]
            for record in v2_by_base[base_index]:
                single_join_checks += 1
                if record["payload_mask"] & ~missing:
                    continue
                if record["extra_block_mask"] & base_blocks:
                    continue
                assert (record["class_mask"]
                        == row_class_masks[base_index]
                        | record["payload_mask"])
                assert record["block_mask"] & base_blocks == own_block
                eligible_v2.append((position, record))
            for record in v3_by_base[base_index]:
                single_join_checks += 1
                if record["payload_mask"] != missing:
                    continue
                if record["extra_block_mask"] & base_blocks:
                    continue
                assert record["block_mask"] & base_blocks == own_block
                eligible_v3.append((position, record))
                single_solutions += 1

        for left_index, (left_position, left) in enumerate(eligible_v2):
            for right_position, right in eligible_v2[left_index + 1:]:
                if left_position == right_position:
                    continue
                double_join_checks += 1
                if left["payload_mask"] & right["payload_mask"]:
                    continue
                if left["payload_mask"] | right["payload_mask"] != missing:
                    continue
                if left["extra_block_mask"] & right["extra_block_mask"]:
                    continue
                double_solutions += 1

        cover_records.append({
            "case": cover["case"],
            "missing_class_mask_hex": format(missing, "030x"),
            "eligible_v2_records": len(eligible_v2),
            "eligible_v3_solutions": len(eligible_v3),
        })

    if single_solutions or double_solutions:
        raise AssertionError("a joined r=2 sharp completion exists")
    return {
        "forced_X_J_F": [4, 0, 20],
        "base_histogram": {"3": 4, "5": 20},
        "sharp_reset_distributions": sharp_reset_distributions(),
        "base_case_counts": case_counts,
        "base_covers": len(covers),
        "base_cover_orbit_audit": orbit_stats,
        "distinct_target_base_rows": len(target_bases),
        "v2_mapping_audit": v2_stats,
        "v3_target_audit": v3_stats,
        "single_component_record_checks": single_join_checks,
        "double_component_pair_checks": double_join_checks,
        "single_v3_solutions": single_solutions,
        "double_v2_solutions": double_solutions,
        "cover_records": cover_records,
        "solutions": 0,
    }


def run_audit():
    model = TemplateModel()
    joined = JoinedModel(model)
    templates = sharp_templates(model)

    # Equality arithmetic, recomputed rather than accepted as input.
    arithmetic = {}
    for r in (1, 2):
        k = 26 - r
        u = 10 - r
        possibilities = []
        for resets in range(6):
            for loops in range(u + 1):
                full = k - resets - loops
                if full < 0 or 2 * resets + loops > u:
                    continue
                if full > 12 + 2 * resets:  # three audited trail capacities
                    continue
                possibilities.append((resets, loops, full))
        expected = [(4, 1, 20)] if r == 1 else [(4, 0, 20)]
        assert possibilities == expected, (r, possibilities)
        arithmetic[str(r)] = {
            "k": k,
            "u": u,
            "possibilities": [list(row) for row in possibilities],
        }

    r1 = audit_r1_loop_obstruction(model, templates)

    # Exhausting every anchored v=2 component explicitly covers the hidden
    # joined component at r=1, whether it is a reset, loop, or full component.
    # Payload can only add class/block restrictions to the base-row audit.
    all_bases = {
        index for index, states in enumerate(joined.candidate_states)
        if len(states) in (3, 4, 5)
    }
    v2_by_base, v2_stats = enumerate_v2_mapping(joined, all_bases)
    r1["v2_joined_component_mapping_audit"] = v2_stats
    r2 = audit_r2_payload_completions(
        model, joined, templates, v2_by_base, v2_stats
    )
    assert r1["solutions"] == r2["solutions"] == 0
    return {
        "format": "frontier-m2-r12-joined-template-certificate-v1",
        "arithmetic": arithmetic,
        "base_row_payload_classes_per_merge": 4,
        "r1": r1,
        "r2": r2,
        "source_sha256": hashlib.sha256(
            pathlib.Path(__file__).read_bytes()
        ).hexdigest(),
        "solutions": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate")
    args = parser.parse_args()
    result = run_audit()
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.certificate:
        path = pathlib.Path(args.certificate)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(rendered)
    print(rendered, end="")
    print(
        "SHARP_M2_R12_JOINED_TEMPLATES_OK",
        "r1_loop_insertions", result["r1"]["compatible_insertions"],
        "r2_base_covers", result["r2"]["base_covers"],
        "r2_v3_solutions", result["r2"]["single_v3_solutions"],
        "r2_v2_pair_solutions", result["r2"]["double_v2_solutions"],
    )
    return 0



if __name__ == "__main__":
    raise SystemExit(main())
