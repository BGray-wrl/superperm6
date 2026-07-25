#!/usr/bin/env python3
"""Independent string verifier for the sharp joined r=1,2 certificate."""

from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import pathlib

from verify_reset_phase_lemma import (
    F,
    IDENTITY,
    canonical_rotation,
    instance,
    rotate,
)


ALL_CLASSES = (1 << 120) - 1


def popcount(value):
    return bin(value).count("1")


class StringModel:
    def __init__(self):
        self.by_alpha = instance()
        self.rows = {}
        self.row_states = {}
        for group in self.by_alpha.values():
            for row in group:
                block, start, length, alpha, beta, classes = row
                assert alpha == start[:3]
                key = (start, length)
                assert key not in self.rows
                self.rows[key] = row
                states = []
                state = start
                for _ in range(length):
                    states.append(state)
                    state = F(state)
                self.row_states[row] = tuple(states)
                assert len(classes) == length
        assert len(self.rows) == 3600

    def normalized_trails(self, lengths):
        lengths = tuple(lengths)
        result = []

        def visit(position, path, blocks, classes):
            if position == len(lengths):
                result.append(path)
                return
            for row in self.by_alpha.get(path[-1][4], ()):
                block, _, length, _, _, covered = row
                if length != lengths[position]:
                    continue
                if block in blocks or covered & classes:
                    continue
                visit(
                    position + 1,
                    path + (row,),
                    blocks | {block},
                    classes | covered,
                )

        for row in self.by_alpha[IDENTITY[:3]]:
            block, start, length, _, _, classes = row
            if start == IDENTITY and length == lengths[0]:
                visit(1, (row,), {block}, classes)
        return tuple(result)

    @staticmethod
    def pattern(segments):
        result = []
        for full_count in segments[:-1]:
            result.extend([5] * full_count)
            result.append(3)
        result.extend([5] * segments[-1])
        return tuple(result)

    @staticmethod
    def masks(path):
        blocks = set()
        classes = set()
        for block, _, _, _, _, covered in path:
            assert block not in blocks and not classes & covered
            blocks.add(block)
            classes.update(covered)
        return (
            sum(1 << state_class for state_class in classes),
            sum(1 << block for block in blocks),
        )

    def images(self, path):
        result = {}
        for labels in itertools.permutations("012345"):
            translation = str.maketrans("012345", "".join(labels))
            image = tuple(
                self.rows[(row[1].translate(translation), row[2])]
                for row in path
            )
            key = tuple((row[0], row[1], row[2]) for row in image)
            result[key] = self.masks(image) + (image,)
        return tuple(result.values())


class StringJoinedModel:
    def __init__(self, model):
        self.model = model
        self.permutations = tuple(
            "".join(row) for row in itertools.permutations("012345")
        )
        class_names = sorted({
            canonical_rotation(state) for state in self.permutations
        })
        self.class_index = {name: index
                            for index, name in enumerate(class_names)}
        self.state_class = {
            state: self.class_index[canonical_rotation(state)]
            for state in self.permutations
        }
        unseen = set(self.permutations)
        blocks = []
        state_block = {}
        while unseen:
            start = min(unseen)
            orbit = []
            state = start
            for _ in range(5):
                orbit.append(state)
                unseen.remove(state)
                state = F(state)
            assert state == start
            block = len(blocks)
            for state in orbit:
                state_block[state] = block
            blocks.append(tuple(orbit))
        self.blocks = tuple(blocks)
        self.state_block = state_block
        assert len(self.blocks) == 144
        for row, states in model.row_states.items():
            assert all(self.state_block[state] == row[0] for state in states)

    @staticmethod
    def next_selected_rotation(state, selected):
        target = rotate(state)
        while target not in selected:
            target = rotate(target)
        return target

    def expansion(self, base, extras):
        base_block, _, length, expected_alpha, expected_beta, base_classes = base
        extras = tuple(sorted(extras))
        if base_block in extras or len(extras) != len(set(extras)):
            return None
        component_blocks = (base_block,) + extras
        vertices = len(component_blocks)
        if vertices not in (2, 3) or length not in (3, 4, 5):
            return None
        base_states = self.model.row_states[base]
        holes = set(self.blocks[base_block]) - set(base_states)
        if len(holes) != 5 - length:
            return None
        universe = set()
        for block in component_blocks:
            universe.update(self.blocks[block])
        selected = universe - holes

        by_class = collections.defaultdict(list)
        for state in selected:
            by_class[self.state_class[state]].append(state)
        if sum(len(states) - 1 for states in by_class.values()) != vertices - 1:
            return None

        A = {state: state for state in holes}
        edges = []
        for states in by_class.values():
            for state in states:
                A[state] = self.next_selected_rotation(state, selected)
            if len(states) > 1:
                anchor = self.state_block[states[0]]
                for state in states[1:]:
                    other = self.state_block[state]
                    if anchor == other:
                        return None
                    edges.append((anchor, other))
        if len(edges) != vertices - 1:
            return None
        adjacency = {block: set() for block in component_blocks}
        for left, right in edges:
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
        if len(reached) != vertices:
            return None

        T = {state: F(A[state]) for state in universe}
        if any(target not in universe for target in T.values()):
            return None
        if len(set(T.values())) != len(universe):
            return None
        orbit = []
        state = min(universe)
        while state not in orbit:
            orbit.append(state)
            state = T[state]
        if state != orbit[0] or len(orbit) != len(universe):
            return None
        inverse = {target: source for source, target in T.items()}

        if holes:
            exits = [state for state in holes if T[state] not in holes]
            entries = [state for state in holes if inverse[state] not in holes]
            if len(exits) != 1 or len(entries) != 1:
                return None
            start = T[exits[0]]
            last = inverse[entries[0]]
            if start != base_states[0]:
                return None
        else:
            start = base_states[0]
            last = inverse[start]
        alpha = start[:3]
        beta = rotate(A[last], 5)[-3:]
        if alpha != expected_alpha or beta != expected_beta:
            return None

        class_mask = sum(1 << state_class for state_class in by_class)
        base_mask = sum(1 << state_class for state_class in base_classes)
        if base_mask & class_mask != base_mask:
            return None
        payload = class_mask ^ base_mask
        if popcount(payload) != 4 * (vertices - 1):
            return None
        extra_blocks = sum(1 << block for block in extras)
        multiplicities = tuple(sorted(
            (len(states) for states in by_class.values() if len(states) > 1),
            reverse=True,
        ))
        if vertices == 2 and multiplicities != (2,):
            return None
        if vertices == 3 and multiplicities not in ((3,), (2, 2)):
            return None
        return {
            "payload": payload,
            "extra_blocks": extra_blocks,
            "multiplicities": multiplicities,
            "length": length,
        }


def templates(model):
    shapes = {"T2": (3, 2, 3), "T1": (3, 3), "T0": (4,)}
    result = {}
    for name, shape in shapes.items():
        trails = model.normalized_trails(model.pattern(shape))
        assert len(trails) == 1
        result[name] = trails[0]
    return result


def base_covers(model, sharp):
    images = {name: model.images(path) for name, path in sharp.items()}
    assert all(len(rows) == 720 for rows in images.values())
    first = sharp["T2"]
    first_classes, first_blocks = model.masks(first)
    raw = []
    counts = []
    for second_name, third_name in (("T2", "T0"), ("T1", "T1")):
        disjoint = 0
        count = 0
        for second_classes, second_blocks, second in images[second_name]:
            if first_classes & second_classes or first_blocks & second_blocks:
                continue
            disjoint += 1
            occupied_classes = first_classes | second_classes
            occupied_blocks = first_blocks | second_blocks
            for third_classes, third_blocks, third in images[third_name]:
                if (occupied_classes & third_classes
                        or occupied_blocks & third_blocks):
                    continue
                path = first + second + third
                classes, blocks = model.masks(path)
                assert popcount(classes) == 112 and popcount(blocks) == 24
                raw.append((
                    second_name, third_name, path, classes, blocks,
                    (first, second, third),
                ))
                count += 1
        counts.append({
            "second": second_name,
            "third": third_name,
            "disjoint_second_images": disjoint,
            "normalized_base_covers_before_trail_swap": count,
        })

    representatives = {}
    orbit_sizes = collections.Counter()
    for record in raw:
        second_name, third_name, _, _, _, trails = record
        first, second, third = trails
        orbit = set()
        for labels in itertools.permutations("012345"):
            translation = str.maketrans("012345", "".join(labels))

            def image(path):
                return tuple(
                    model.rows[(row[1].translate(translation), row[2])]
                    for row in path
                )

            first_image = image(first)
            second_image = image(second)
            third_image = image(third)
            if (second_name, third_name) == ("T2", "T0"):
                key = (tuple(sorted((first_image, second_image))), third_image)
            else:
                key = (first_image, tuple(sorted((second_image, third_image))))
            orbit.add(key)
        assert len(orbit) == 720
        orbit_sizes[len(orbit)] += 1
        representatives.setdefault(min(orbit), record)
    result = list(representatives.values())
    assert len(raw) == 16 and len(result) == 8
    counts[0]["base_cover_orbits_after_trail_swap"] = len(result)
    counts[1]["base_cover_orbits_after_trail_swap"] = 0
    stats = {
        "normalized_covers_before_trail_swap": len(raw),
        "cover_orbits_after_trail_swap": len(result),
        "S6_orbit_size_counts_before_trail_swap": {
            str(size): count for size, count in sorted(orbit_sizes.items())
        },
    }
    return result, counts, stats


def recompute():
    model = StringModel()
    joined = StringJoinedModel(model)
    sharp = templates(model)

    loop_outcomes = {}
    loop_checks = 0
    loop_solutions = 0
    for name in ("T2", "T1", "T0"):
        lengths = tuple(row[2] for row in sharp[name])
        outcomes = []
        for gap in range(len(lengths) + 1):
            count = len(model.normalized_trails(
                lengths[:gap] + (4,) + lengths[gap:]
            ))
            outcomes.append(count)
            loop_checks += 1
            loop_solutions += count
        loop_outcomes[name] = outcomes
    assert loop_checks == 24 and loop_solutions == 0

    covers, case_counts, orbit_stats = base_covers(model, sharp)
    assert len(covers) == 8
    targets = {row for _, _, path, _, _, _ in covers for row in path}

    v2_cache = {row: [] for row in targets}
    v2_by_length = collections.Counter()
    v2_attempts = 0
    for row in model.rows.values():
        if row[2] not in (3, 4, 5):
            continue
        for other in range(144):
            if other == row[0]:
                continue
            v2_attempts += 1
            record = joined.expansion(row, (other,))
            if record is None:
                continue
            v2_by_length[row[2]] += 1
            if row in v2_cache:
                v2_cache[row].append(record)

    v3_cache = {row: [] for row in targets}
    v3_by_length = collections.Counter()
    v3_by_multiplicity = collections.Counter()
    v3_attempts = 0
    for row in sorted(targets, key=lambda item: (item[0], item[1], item[2])):
        choices = [block for block in range(144) if block != row[0]]
        for extras in itertools.combinations(choices, 2):
            v3_attempts += 1
            record = joined.expansion(row, extras)
            if record is None:
                continue
            v3_cache[row].append(record)
            v3_by_length[row[2]] += 1
            key = ",".join(str(value) for value in record["multiplicities"])
            v3_by_multiplicity[key] += 1

    record_checks = 0
    pair_checks = 0
    v3_solutions = 0
    v2_solutions = 0
    cover_records = []
    for (second_name, third_name, path, base_classes, base_blocks,
         _) in covers:
        missing = ALL_CLASSES ^ base_classes
        eligible_v2 = []
        eligible_v3 = []
        for position, row in enumerate(path):
            for record in v2_cache[row]:
                record_checks += 1
                if record["payload"] & ~missing:
                    continue
                if record["extra_blocks"] & base_blocks:
                    continue
                eligible_v2.append((position, record))
            for record in v3_cache[row]:
                record_checks += 1
                if record["payload"] != missing:
                    continue
                if record["extra_blocks"] & base_blocks:
                    continue
                eligible_v3.append((position, record))
                v3_solutions += 1
        for index, (left_position, left) in enumerate(eligible_v2):
            for right_position, right in eligible_v2[index + 1:]:
                if left_position == right_position:
                    continue
                pair_checks += 1
                if left["payload"] & right["payload"]:
                    continue
                if left["payload"] | right["payload"] != missing:
                    continue
                if left["extra_blocks"] & right["extra_blocks"]:
                    continue
                v2_solutions += 1
        cover_records.append({
            "case": [second_name, third_name],
            "missing_class_mask_hex": format(missing, "030x"),
            "eligible_v2_records": len(eligible_v2),
            "eligible_v3_solutions": len(eligible_v3),
        })
    assert v3_solutions == v2_solutions == 0

    v2_stats = {
        "anchored_attempts": v2_attempts,
        "valid_anchored_components_by_base_length": {
            str(length): v2_by_length[length] for length in (3, 4, 5)
        },
        "valid_anchored_components": sum(v2_by_length.values()),
    }
    r1 = {
        "forced_X_J_F": [4, 1, 20],
        "base_histogram": {"3": 4, "4": 1, "5": 20},
        "sharp_reset_distributions": [[2, 2, 0], [2, 1, 1]],
        "gap_checks": loop_checks,
        "by_template": loop_outcomes,
        "compatible_insertions": loop_solutions,
        "solutions": 0,
        "v2_joined_component_mapping_audit": v2_stats,
    }
    r2 = {
        "forced_X_J_F": [4, 0, 20],
        "base_histogram": {"3": 4, "5": 20},
        "sharp_reset_distributions": [[2, 2, 0], [2, 1, 1]],
        "base_case_counts": case_counts,
        "base_covers": len(covers),
        "base_cover_orbit_audit": orbit_stats,
        "distinct_target_base_rows": len(targets),
        "v2_mapping_audit": v2_stats,
        "v3_target_audit": {
            "anchored_attempts": v3_attempts,
            "valid_anchored_components_by_base_length": {
                str(length): v3_by_length[length] for length in (3, 5)
            },
            "valid_anchored_components_by_multiplicity": {
                key: v3_by_multiplicity[key]
                for key in sorted(v3_by_multiplicity)
            },
            "valid_anchored_components": sum(v3_by_length.values()),
        },
        "single_component_record_checks": record_checks,
        "double_component_pair_checks": pair_checks,
        "single_v3_solutions": v3_solutions,
        "double_v2_solutions": v2_solutions,
        "cover_records": cover_records,
        "solutions": 0,
    }
    return {"r1": r1, "r2": r2, "solutions": 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate", default="frontier_m2_r12_joined_template_certificate.json"
    )
    args = parser.parse_args()
    certificate_path = pathlib.Path(args.certificate)
    certificate = json.loads(certificate_path.read_text())
    if certificate.get("format") != (
            "frontier-m2-r12-joined-template-certificate-v1"):
        raise ValueError("unexpected certificate format")
    audited = recompute()
    for key, value in audited.items():
        if certificate.get(key) != value:
            raise ValueError("certificate mismatch in " + key)
    print(
        "SHARP_M2_R12_JOINED_TEMPLATE_VERIFY_OK",
        "certificate_sha256",
        hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
        "verifier_sha256",
        hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
