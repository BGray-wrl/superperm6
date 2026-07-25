#!/usr/bin/env python3
"""Necessary six-hidden-block incidence audit for m=4,a=b=0,r=6.

Weighted phase capacity leaves one 22-interval skeleton and two normalized
concrete base trails.  Any forest expansion uses six further, distinct F
blocks.  Every one of the 24 classes missing from the base trail must occur
in at least one of those blocks.  This script exhausts that deliberately
relaxed six-block cover problem; it need not reconstruct A or T.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import pathlib

from frontier_m2_r0_templates import ALL_CLASSES, TemplateModel
from residual_868_split_sat import make_instance


SKELETON = (
    5, 5, 5, 3, 5, 5, 3, 5, 5, 2, 5,
    5, 2, 5, 5, 3, 5, 5, 3, 5, 5, 5,
)


def popcount(value):
    return bin(value).count("1")


def hidden_block_cover(block_class_masks, base_blocks, missing):
    """Search all increasing six-block choices with safe union pruning."""

    candidates = [
        (block, class_mask & missing)
        for block, class_mask in enumerate(block_class_masks)
        if not base_blocks & (1 << block) and class_mask & missing
    ]
    # Higher missing-class incidence first makes the exact no-cover audit
    # small; the list position, not the original block id, is canonical.
    candidates.sort(key=lambda row: (-popcount(row[1]), row[0]))
    suffix_union = [0] * (len(candidates) + 1)
    for position in range(len(candidates) - 1, -1, -1):
        suffix_union[position] = (
            suffix_union[position + 1] | candidates[position][1]
        )

    nodes = 0
    failed = set()
    solution = None

    def visit(start, chosen, covered, path):
        nonlocal nodes, solution
        nodes += 1
        if covered == missing:
            # At most six blocks already suffice.  If fewer were used, any
            # unused non-base blocks can pad the forest to six; hence this is
            # already a witness to the relaxed necessary condition.
            solution = path
            return True
        slots = 6 - chosen
        if slots == 0 or start == len(candidates):
            return False
        if (covered | suffix_union[start]) != missing:
            return False
        uncovered = missing & ~covered
        largest_gains = sorted(
            (popcount(mask & uncovered)
             for _, mask in candidates[start:]),
            reverse=True,
        )[:slots]
        if sum(largest_gains) < popcount(uncovered):
            return False

        key = (start, chosen, covered)
        if key in failed:
            return False
        for position in range(start, len(candidates)):
            block, mask = candidates[position]
            if not mask & uncovered:
                continue
            if visit(
                    position + 1, chosen + 1, covered | mask,
                    path + (block,)):
                return True
        failed.add(key)
        return False

    found = visit(0, 0, 0, ())
    coverage_histogram = collections.Counter(
        popcount(mask) for _, mask in candidates
    )
    return {
        "candidate_blocks_meeting_missing_classes": len(candidates),
        "candidate_missing_incidence_histogram": {
            str(size): coverage_histogram[size]
            for size in sorted(coverage_histogram)
        },
        "nodes": nodes,
        "failed_states": len(failed),
        "found": found,
        "solution_blocks": list(solution) if solution is not None else None,
    }


def run_audit():
    model = TemplateModel()
    data = make_instance()
    block_class_masks = tuple(
        sum(1 << data["state_class"][state] for state in block["states"])
        for block in data["blocks"]
    )
    assert len(block_class_masks) == 144
    assert all(popcount(mask) == 5 for mask in block_class_masks)

    trails = model.normalized_trails(SKELETON)
    assert len(trails) == 2
    trail_records = []
    for path in trails:
        base_classes, base_blocks = model.masks(path)
        assert popcount(base_classes) == 96
        assert popcount(base_blocks) == 22
        missing = ALL_CLASSES ^ base_classes
        assert popcount(missing) == 24
        cover = hidden_block_cover(block_class_masks, base_blocks, missing)
        assert not cover["found"]
        trail_records.append({
            "missing_class_mask_hex": format(missing, "030x"),
            "base_block_mask_hex": format(base_blocks, "036x"),
            "six_hidden_block_cover": cover,
        })

    return {
        "format": "frontier-m4-r6-hidden-block-certificate-v1",
        "skeleton": list(SKELETON),
        "normalized_base_trails": len(trails),
        "base_exposed_classes": 96,
        "base_blocks": 22,
        "forest_joins": 6,
        "hidden_classes": 24,
        "trail_records": trail_records,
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
        "M4_R6_HIDDEN_BLOCK_OK",
        "base_trails", result["normalized_base_trails"],
        "nodes", [
            row["six_hidden_block_cover"]["nodes"]
            for row in result["trail_records"]
        ],
        "solutions", result["solutions"],
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
