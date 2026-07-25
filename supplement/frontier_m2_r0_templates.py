#!/usr/bin/env python3
"""Deterministic template certificate for the two sharp m=2,r=0 rows.

The reset-capacity equality leaves only a handful of directed length
patterns.  This checker enumerates their exact class-disjoint macrotrails,
closes each normalized trail under all 720 alphabet relabelings, and checks
the remaining three-trail exact covers by bit masks.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import pathlib

from residual_868_sat import rotate
from residual_869_m2_r0_sat import make_instance


IDENTITY = tuple(range(6))
ALL_CLASSES = (1 << 120) - 1


class TemplateModel:
    def __init__(self):
        _, classes, self.candidates, _, _ = make_instance()
        assert len(classes) == 120 and len(self.candidates) == 3600
        self.triples = tuple(itertools.permutations(range(6), 3))
        triple_index = {
            triple: index for index, triple in enumerate(self.triples)
        }
        self.labels = []
        self.by_alpha = [[] for _ in self.triples]
        self.by_states = {}
        for index, candidate in enumerate(self.candidates):
            alpha = triple_index[candidate["states"][0][:3]]
            beta = triple_index[rotate(candidate["states"][-1], 5)[-3:]]
            self.labels.append((alpha, beta))
            self.by_alpha[alpha].append(index)
            key = tuple(candidate["states"])
            assert key not in self.by_states
            self.by_states[key] = index
        assert all(len(group) == 30 for group in self.by_alpha)

    def normalized_trails(self, lengths):
        """All trails with the first interval start fixed to 012345."""

        lengths = tuple(lengths)
        if not lengths:
            return ()
        result = []

        def visit(position, path, blocks, classes, required_alpha):
            if position == len(lengths):
                result.append(path)
                return
            for candidate_index in self.by_alpha[required_alpha]:
                candidate = self.candidates[candidate_index]
                covered = set(candidate["covered"])
                if len(candidate["states"]) != lengths[position]:
                    continue
                if candidate["block"] in blocks or covered & classes:
                    continue
                visit(
                    position + 1,
                    path + (candidate_index,),
                    blocks | {candidate["block"]},
                    classes | covered,
                    self.labels[candidate_index][1],
                )

        for candidate_index, candidate in enumerate(self.candidates):
            if (candidate["states"][0] != IDENTITY
                    or len(candidate["states"]) != lengths[0]):
                continue
            visit(
                1,
                (candidate_index,),
                {candidate["block"]},
                set(candidate["covered"]),
                self.labels[candidate_index][1],
            )
        return tuple(result)

    @staticmethod
    def length_pattern(segments, reset_length=3):
        result = []
        for full_count in segments[:-1]:
            result.extend([5] * full_count)
            result.append(reset_length)
        result.extend([5] * segments[-1])
        return tuple(result)

    def masks(self, path):
        class_mask = 0
        block_mask = 0
        for candidate_index in path:
            candidate = self.candidates[candidate_index]
            block_bit = 1 << candidate["block"]
            assert not block_mask & block_bit
            block_mask |= block_bit
            for state_class in candidate["covered"]:
                class_bit = 1 << state_class
                assert not class_mask & class_bit
                class_mask |= class_bit
        return class_mask, block_mask

    def images(self, path):
        images = {}
        for labels in itertools.permutations(range(6)):
            translated = []
            for candidate_index in path:
                states = self.candidates[candidate_index]["states"]
                image_states = tuple(
                    tuple(labels[symbol] for symbol in state)
                    for state in states
                )
                translated.append(self.by_states[image_states])
            image = tuple(translated)
            class_mask, block_mask = self.masks(image)
            images[image] = (class_mask, block_mask, image)
        return tuple(images.values())


def feasible_segment_patterns(model, reset_count):
    """Return feasible segment tuples indexed by their number of fulls."""

    result = {}
    if reset_count == 0:
        segment_choices = ((full_count,) for full_count in range(1, 6))
    else:
        # The separately audited end/reset lemma bounds every segment by 3.
        segment_choices = itertools.product(
            range(4), repeat=reset_count + 1
        )
    for segments in segment_choices:
        lengths = model.length_pattern(segments)
        trails = model.normalized_trails(lengths)
        if trails:
            result.setdefault(sum(segments), []).append(
                (tuple(segments), trails)
            )
    return result


def unique_template(model, segments):
    lengths = model.length_pattern(segments)
    trails = model.normalized_trails(lengths)
    if len(trails) != 1:
        raise AssertionError((segments, len(trails)))
    return trails[0]


def audit_pattern_b_loops(model, templates):
    """Check every possible gap for one of the required length-four loops."""

    checks = 0
    compatible = 0
    by_name = {}
    for name in ("T2", "T1", "T0"):
        base = tuple(
            len(model.candidates[index]["states"])
            for index in templates[name]
        )
        outcomes = []
        for gap in range(len(base) + 1):
            augmented = base[:gap] + (4,) + base[gap:]
            count = len(model.normalized_trails(augmented))
            outcomes.append(count)
            checks += 1
            compatible += count
        by_name[name] = outcomes
    if compatible:
        raise AssertionError("a loop fits into a capacity-sharp trail")
    return {
        "gap_checks": checks,
        "compatible_normalized_trails": compatible,
        "by_template": by_name,
    }


def audit_pattern_a_exact_covers(model, templates):
    variants = {
        name: model.images(path) for name, path in templates.items()
    }
    assert all(len(rows) == 720 for rows in variants.values())

    first_path = templates["T2"]
    first_class, first_block = model.masks(first_path)
    cases = (
        ("T2dL", "T1"),
        ("T2dR", "T1"),
        ("T2", "T1dL"),
        ("T2", "T1dR"),
    )
    records = []
    total_solutions = 0
    for second_name, third_name in cases:
        third_by_classes = {}
        for row in variants[third_name]:
            third_by_classes.setdefault(row[0], []).append(row)
        disjoint_seconds = 0
        complement_candidates = 0
        solutions = 0
        for second_class, second_block, _ in variants[second_name]:
            if first_class & second_class or first_block & second_block:
                continue
            disjoint_seconds += 1
            needed = ALL_CLASSES ^ (first_class | second_class)
            rows = third_by_classes.get(needed, ())
            complement_candidates += len(rows)
            for _, third_block, _ in rows:
                if first_block & third_block or second_block & third_block:
                    continue
                solutions += 1
        total_solutions += solutions
        records.append({
            "second": second_name,
            "third": third_name,
            "second_images": len(variants[second_name]),
            "disjoint_second_images": disjoint_seconds,
            "class_complement_candidates": complement_candidates,
            "solutions": solutions,
        })
    if total_solutions:
        raise AssertionError("sharp pattern A has a three-trail exact cover")
    return {
        "variant_counts": {
            name: len(rows) for name, rows in variants.items()
        },
        "cases": records,
        "solutions": total_solutions,
    }


def run_audit():
    model = TemplateModel()
    feasible = {
        reset_count: feasible_segment_patterns(model, reset_count)
        for reset_count in range(6)
    }
    capacities = tuple(max(rows) for rows in feasible.values())
    assert capacities == (4, 6, 8, 8, 10, 10)

    expected_relevant = {
        (0, 4): {(4,)},
        (1, 6): {(3, 3)},
        (1, 5): {(2, 3), (3, 2)},
        (2, 8): {(3, 2, 3)},
        (2, 7): {(2, 2, 3), (3, 2, 2)},
    }
    for (reset_count, full_count), expected in expected_relevant.items():
        actual = {
            segments for segments, _ in feasible[reset_count][full_count]
        }
        assert actual == expected, (reset_count, full_count, actual)

    # These are exactly the loop-erased patterns that survive the global
    # reset distribution and full-capacity arithmetic.
    template_segments = {
        "T2": (3, 2, 3),
        "T2dL": (2, 2, 3),
        "T2dR": (3, 2, 2),
        "T1": (3, 3),
        "T1dL": (2, 3),
        "T1dR": (3, 2),
        "T0": (4,),
    }
    templates = {
        name: unique_template(model, segments)
        for name, segments in template_segments.items()
    }

    pattern_b = audit_pattern_b_loops(model, templates)
    pattern_a = audit_pattern_a_exact_covers(model, templates)
    source_hash = hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()
    return {
        "format": "frontier-m2-r0-template-certificate-v1",
        "candidate_count": len(model.candidates),
        "triple_count": len(model.triples),
        "capacity_by_length3_reset_count": list(capacities),
        "template_segments": {
            name: list(segments)
            for name, segments in template_segments.items()
        },
        "normalized_template_counts": {
            name: 1 for name in templates
        },
        "pattern_a": pattern_a,
        "pattern_b": pattern_b,
        "source_sha256": source_hash,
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
        "SHARP_M2_R0_TEMPLATES_OK",
        "capacities", result["capacity_by_length3_reset_count"],
        "pattern_a_solutions", result["pattern_a"]["solutions"],
        "pattern_b_loop_insertions",
        result["pattern_b"]["compatible_normalized_trails"],
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
