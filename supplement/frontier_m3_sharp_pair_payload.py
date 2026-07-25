#!/usr/bin/env python3
"""Exact sharp-trail pair and hidden-block audit for m=3,a=b=0.

For r=0,...,7 the weighted component bound is sharp on two trails.  This
program enumerates every normalized one-trail equality template, all 720
images of the second trail, and then a relaxed incidence cover by the r
additional F blocks.  The already-certified reset inequality handles r>=8.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import pathlib

from frontier_m2_r0_templates import ALL_CLASSES, IDENTITY, TemplateModel
from residual_868_split_sat import make_instance


COMPONENT_BOUND = (
    4, 5, 7, 8, 10, 11, 12, 13,
    14, 15, 16, 17, 19, 20, 22, 23,
)
EXPECTED_TEMPLATE_COUNTS = (
    1, 0, 1, 0, 1, 0, 0, 2,
    2, 20, 28, 10, 4, 0, 2, 0,
)


def popcount(value):
    return bin(value).count("1")


class SharpTrailEnumerator:
    def __init__(self, model):
        self.model = model
        self.class_masks = []
        self.block_masks = []
        self.identity_by_length = {}
        self.by_alpha_length = {
            (alpha, length): []
            for alpha in range(120) for length in range(1, 6)
        }
        for index, candidate in enumerate(model.candidates):
            self.class_masks.append(sum(
                1 << value for value in candidate["covered"]
            ))
            self.block_masks.append(1 << candidate["block"])
            alpha = model.labels[index][0]
            self.by_alpha_length[alpha, len(candidate["states"])].append(
                index
            )
            if candidate["states"][0] == IDENTITY:
                length = len(candidate["states"])
                assert length not in self.identity_by_length
                self.identity_by_length[length] = index
        assert set(self.identity_by_length) == {1, 2, 3, 4, 5}

    def enumerate(self, rows, total_length):
        paths = []
        failed = set()
        nodes = 0

        def visit(beta, classes, blocks, rows_left, length_left, path):
            nonlocal nodes
            nodes += 1
            if rows_left == 0:
                if length_left == 0:
                    paths.append(path)
                    return True
                return False
            if (length_left < rows_left
                    or length_left > 5 * rows_left
                    or length_left > 120 - popcount(classes)):
                return False
            key = (beta, classes, blocks, rows_left, length_left)
            if key in failed:
                return False
            found = False
            low = max(1, length_left - 5 * (rows_left - 1))
            high = min(5, length_left - (rows_left - 1))
            for length in range(high, low - 1, -1):
                for index in self.by_alpha_length[beta, length]:
                    class_mask = self.class_masks[index]
                    block_mask = self.block_masks[index]
                    if classes & class_mask or blocks & block_mask:
                        continue
                    if visit(
                            self.model.labels[index][1],
                            classes | class_mask, blocks | block_mask,
                            rows_left - 1, length_left - length,
                            path + (index,)):
                        found = True
            if not found:
                failed.add(key)
            return found

        low = max(1, total_length - 5 * (rows - 1))
        high = min(5, total_length - (rows - 1))
        for length in range(high, low - 1, -1):
            index = self.identity_by_length[length]
            visit(
                self.model.labels[index][1], self.class_masks[index],
                self.block_masks[index], rows - 1,
                total_length - length, (index,),
            )
        return tuple(paths), nodes, len(failed)


def hidden_block_cover(block_class_masks, base_blocks, missing, target):
    if target == 0:
        return {
            "candidate_blocks_meeting_missing_classes": 0,
            "candidate_missing_incidence_histogram": {},
            "nodes": 1,
            "failed_states": 0,
            "found": missing == 0,
        }
    candidates = [
        (block, mask & missing)
        for block, mask in enumerate(block_class_masks)
        if not base_blocks & (1 << block) and mask & missing
    ]
    candidates.sort(key=lambda row: (-popcount(row[1]), row[0]))
    suffix = [0] * (len(candidates) + 1)
    for position in range(len(candidates) - 1, -1, -1):
        suffix[position] = suffix[position + 1] | candidates[position][1]
    nodes = 0
    failed = set()

    def visit(start, chosen, covered):
        nonlocal nodes
        nodes += 1
        if covered == missing:
            return True
        slots = target - chosen
        if slots == 0 or start == len(candidates):
            return False
        if covered | suffix[start] != missing:
            return False
        uncovered = missing & ~covered
        gains = sorted(
            (popcount(mask & uncovered) for _, mask in candidates[start:]),
            reverse=True,
        )[:slots]
        if sum(gains) < popcount(uncovered):
            return False
        key = (start, chosen, covered)
        if key in failed:
            return False
        for position in range(start, len(candidates)):
            mask = candidates[position][1]
            if not mask & uncovered:
                continue
            if visit(position + 1, chosen + 1, covered | mask):
                return True
        failed.add(key)
        return False

    found = visit(0, 0, 0)
    histogram = collections.Counter(popcount(mask) for _, mask in candidates)
    return {
        "candidate_blocks_meeting_missing_classes": len(candidates),
        "candidate_missing_incidence_histogram": {
            str(size): histogram[size] for size in sorted(histogram)
        },
        "nodes": nodes,
        "failed_states": len(failed),
        "found": found,
    }


def translated_images(model, path):
    images = model.images(path)
    assert len(images) == 720
    return images


def run_audit():
    model = TemplateModel()
    enumerator = SharpTrailEnumerator(model)
    templates = []
    template_stats = []
    for holes, components in enumerate(COMPONENT_BOUND):
        paths, nodes, failed = enumerator.enumerate(
            components, 5 * components - holes
        )
        templates.append(paths)
        template_stats.append({
            "holes": holes,
            "components": components,
            "total_length": 5 * components - holes,
            "normalized_trails": len(paths),
            "nodes": nodes,
            "failed_states": failed,
        })
    assert tuple(len(rows) for rows in templates) == EXPECTED_TEMPLATE_COUNTS

    data = make_instance()
    block_class_masks = tuple(
        sum(1 << data["state_class"][state] for state in block["states"])
        for block in data["blocks"]
    )
    assert len(block_class_masks) == 144
    image_cache = {
        path: translated_images(model, path)
        for paths in templates for path in paths
    }

    rows = []
    expected_pairs = (20160, 51840, 28800, 2880, 2880, 0, 0, 720)
    expected_disjoint = (0, 0, 0, 0, 4, 0, 0, 19)
    for r in range(8):
        holes = 15 - r
        components = 27 - r
        pair_checks = 0
        disjoint = []
        split_records = []
        for left_holes in range(holes + 1):
            right_holes = holes - left_holes
            if (COMPONENT_BOUND[left_holes]
                    + COMPONENT_BOUND[right_holes] != components):
                continue
            split_checks = 0
            split_disjoint = 0
            for first in templates[left_holes]:
                first_classes, first_blocks = model.masks(first)
                for second in templates[right_holes]:
                    for second_classes, second_blocks, second_image in (
                            image_cache[second]):
                        pair_checks += 1
                        split_checks += 1
                        if (first_classes & second_classes
                                or first_blocks & second_blocks):
                            continue
                        split_disjoint += 1
                        base_classes = first_classes | second_classes
                        base_blocks = first_blocks | second_blocks
                        assert popcount(base_classes) == 120 - 4 * r
                        assert popcount(base_blocks) == components
                        disjoint.append((
                            left_holes, right_holes,
                            base_classes, base_blocks, first, second_image,
                        ))
            split_records.append({
                "left_holes": left_holes,
                "right_holes": right_holes,
                "pair_checks": split_checks,
                "disjoint_base_pairs": split_disjoint,
            })
        assert pair_checks == expected_pairs[r]
        assert len(disjoint) == expected_disjoint[r]

        payload_records = []
        solutions = 0
        for (left_holes, right_holes, base_classes, base_blocks,
             _, _) in disjoint:
            missing = ALL_CLASSES ^ base_classes
            assert popcount(missing) == 4 * r
            cover = hidden_block_cover(
                block_class_masks, base_blocks, missing, r
            )
            solutions += int(cover["found"])
            payload_records.append({
                "left_holes": left_holes,
                "right_holes": right_holes,
                "missing_class_mask_hex": format(missing, "030x"),
                "base_block_mask_hex": format(base_blocks, "036x"),
                "hidden_block_cover": cover,
            })
        assert solutions == 0
        rows.append({
            "r": r,
            "holes": holes,
            "components": components,
            "ordered_split_records": split_records,
            "pair_checks": pair_checks,
            "disjoint_base_pairs": len(disjoint),
            "payload_records": payload_records,
            "payload_solutions": solutions,
            "eliminated": True,
        })

    return {
        "format": "frontier-m3-sharp-pair-payload-certificate-v1",
        "component_bound_0_to_15": list(COMPONENT_BOUND),
        "template_stats": template_stats,
        "normalized_template_counts_0_to_15": list(
            EXPECTED_TEMPLATE_COUNTS
        ),
        "rows_r0_to_r7": rows,
        "r8_to_r15_evidence": (
            "strict extended reset-capacity inequality"
        ),
        "source_sha256": hashlib.sha256(
            pathlib.Path(__file__).read_bytes()
        ).hexdigest(),
        "solutions": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate")
    parser.add_argument("--summary-only", action="store_true")
    args = parser.parse_args()
    result = run_audit()
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.certificate:
        pathlib.Path(args.certificate).write_text(rendered)
    if not args.summary_only:
        print(rendered, end="")
    print(
        "M3_SHARP_PAIR_PAYLOAD_OK",
        "template_counts", result["normalized_template_counts_0_to_15"],
        "pairs", [row["pair_checks"] for row in result["rows_r0_to_r7"]],
        "disjoint", [
            row["disjoint_base_pairs"] for row in result["rows_r0_to_r7"]
        ],
        "solutions", result["solutions"],
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
