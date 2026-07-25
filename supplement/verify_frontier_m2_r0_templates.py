#!/usr/bin/env python3
"""Independent string-model verifier for the sharp m=2,r=0 certificate."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import pathlib

from verify_reset_phase_lemma import IDENTITY, instance


ALL_CLASSES = (1 << 120) - 1


class StringModel:
    def __init__(self):
        self.by_alpha = instance()
        self.rows = {}
        for group in self.by_alpha.values():
            for row in group:
                block, start, length, alpha, beta, classes = row
                assert alpha == start[:3]
                key = (start, length)
                assert key not in self.rows
                self.rows[key] = row
                assert len(classes) == length
        assert len(self.rows) == 3600

    def normalized_trails(self, lengths):
        lengths = tuple(lengths)
        if not lengths:
            return ()
        result = []

        def visit(position, path, blocks, classes):
            if position == len(lengths):
                result.append(path)
                return
            required = path[-1][4]
            for row in self.by_alpha.get(required, ()):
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
        classes = set()
        blocks = set()
        for block, _, _, _, _, covered in path:
            assert block not in blocks and not (classes & covered)
            blocks.add(block)
            classes.update(covered)
        class_mask = sum(1 << value for value in classes)
        block_mask = sum(1 << value for value in blocks)
        return class_mask, block_mask

    def images(self, path):
        result = {}
        for labels in itertools.permutations("012345"):
            translation = str.maketrans("012345", "".join(labels))
            image = tuple(
                self.rows[(row[1].translate(translation), row[2])]
                for row in path
            )
            class_mask, block_mask = self.masks(image)
            key = tuple((row[0], row[1], row[2]) for row in image)
            result[key] = (class_mask, block_mask)
        return tuple(result.values())


def feasible_patterns(model, reset_count):
    if reset_count == 0:
        choices = ((full_count,) for full_count in range(1, 6))
    else:
        choices = itertools.product(range(4), repeat=reset_count + 1)
    result = {}
    for segments in choices:
        trails = model.normalized_trails(model.pattern(segments))
        if trails:
            result.setdefault(sum(segments), []).append(
                (tuple(segments), trails)
            )
    return result


def recompute():
    model = StringModel()
    feasible = {
        reset_count: feasible_patterns(model, reset_count)
        for reset_count in range(6)
    }
    capacities = [max(table) for table in feasible.values()]
    assert capacities == [4, 6, 8, 8, 10, 10]

    segments = {
        "T2": (3, 2, 3),
        "T2dL": (2, 2, 3),
        "T2dR": (3, 2, 2),
        "T1": (3, 3),
        "T1dL": (2, 3),
        "T1dR": (3, 2),
        "T0": (4,),
    }
    templates = {}
    for name, shape in segments.items():
        rows = model.normalized_trails(model.pattern(shape))
        assert len(rows) == 1
        templates[name] = rows[0]

    loop_outcomes = {}
    loop_checks = 0
    loop_solutions = 0
    for name in ("T2", "T1", "T0"):
        base = tuple(row[2] for row in templates[name])
        outcomes = []
        for gap in range(len(base) + 1):
            count = len(model.normalized_trails(
                base[:gap] + (4,) + base[gap:]
            ))
            outcomes.append(count)
            loop_checks += 1
            loop_solutions += count
        loop_outcomes[name] = outcomes
    assert loop_checks == 24 and loop_solutions == 0

    images = {name: model.images(path) for name, path in templates.items()}
    assert all(len(rows) == 720 for rows in images.values())
    first_classes, first_blocks = model.masks(templates["T2"])
    cases = (
        ("T2dL", "T1"),
        ("T2dR", "T1"),
        ("T2", "T1dL"),
        ("T2", "T1dR"),
    )
    case_records = []
    total = 0
    for second_name, third_name in cases:
        third_by_classes = {}
        for class_mask, block_mask in images[third_name]:
            third_by_classes.setdefault(class_mask, []).append(block_mask)
        disjoint = 0
        complement = 0
        solutions = 0
        for second_classes, second_blocks in images[second_name]:
            if (first_classes & second_classes
                    or first_blocks & second_blocks):
                continue
            disjoint += 1
            needed = ALL_CLASSES ^ (first_classes | second_classes)
            candidates = third_by_classes.get(needed, ())
            complement += len(candidates)
            for third_blocks in candidates:
                if (first_blocks & third_blocks
                        or second_blocks & third_blocks):
                    continue
                solutions += 1
        total += solutions
        case_records.append({
            "second": second_name,
            "third": third_name,
            "second_images": len(images[second_name]),
            "disjoint_second_images": disjoint,
            "class_complement_candidates": complement,
            "solutions": solutions,
        })
    assert total == 0
    return {
        "capacity_by_length3_reset_count": capacities,
        "normalized_template_counts": {name: 1 for name in templates},
        "pattern_a": {
            "variant_counts": {
                name: len(rows) for name, rows in images.items()
            },
            "cases": case_records,
            "solutions": total,
        },
        "pattern_b": {
            "by_template": loop_outcomes,
            "compatible_normalized_trails": loop_solutions,
            "gap_checks": loop_checks,
        },
        "solutions": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate", default="frontier_m2_r0_template_certificate.json"
    )
    args = parser.parse_args()
    certificate_path = pathlib.Path(args.certificate)
    certificate = json.loads(certificate_path.read_text())
    if certificate.get("format") != "frontier-m2-r0-template-certificate-v1":
        raise ValueError("unexpected certificate format")
    audited = recompute()
    for key, value in audited.items():
        if certificate.get(key) != value:
            raise ValueError(f"certificate mismatch in {key}")
    certificate_hash = hashlib.sha256(certificate_path.read_bytes()).hexdigest()
    source_hash = hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()
    print(
        "SHARP_M2_R0_TEMPLATE_VERIFY_OK",
        "certificate_sha256", certificate_hash,
        "verifier_sha256", source_hash,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
