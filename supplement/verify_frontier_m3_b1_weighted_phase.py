#!/usr/bin/env python3
"""Independent string verifier for the m=3,a=0,b=1 phase certificate.

The primary checker uses the integer-indexed TemplateModel.  This verifier
reconstructs all 3,600 interval rows from literal permutation strings and
repeats every exact upper/lower threshold query with its own state search.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import pathlib

from verify_reset_phase_lemma import (
    F,
    IDENTITY,
    canonical_rotation,
    instance,
)


HERE = pathlib.Path(__file__).resolve().parent
COMPONENT_CAPACITY = (
    4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20,
    22, 23, 24, 25, 26, 27, 28,
)


def popcount(value):
    return bin(value).count("1")


class StringInteriorSearch:
    """Threshold search built without importing the primary model."""

    def __init__(self):
        words = (
            "".join(symbols)
            for symbols in itertools.permutations("012345")
        )
        names = sorted({canonical_rotation(word) for word in words})
        class_index = {name: index for index, name in enumerate(names)}
        assert len(class_index) == 120

        self.rows = {}
        self.special = {}
        self.identity = {}
        self.special_identity = {}
        row_count = 0
        for alpha, group in instance().items():
            for raw in group:
                block, start, length, row_alpha, beta, classes = raw
                assert alpha == row_alpha == start[:3]
                state = start
                ordered = []
                for _ in range(length):
                    ordered.append(
                        class_index[canonical_rotation(state)]
                    )
                    state = F(state)
                assert frozenset(ordered) == classes
                mask = sum(1 << value for value in ordered)
                row = (block, start, beta, mask, length)
                self.rows.setdefault((alpha, length), []).append(row)
                if start == IDENTITY:
                    assert length not in self.identity
                    self.identity[length] = row
                for omitted in range(1, length):
                    cost = 5 - length + omitted
                    if cost not in (1, 2, 3):
                        continue
                    # A genuine second gap is separated from the retained
                    # gap on both sides by selected states.
                    for offset in range(1, length - omitted):
                        retained = (
                            ordered[:offset]
                            + ordered[offset + omitted:]
                        )
                        assert len(retained) == 5 - cost
                        item = (
                            block, start, beta,
                            sum(1 << value for value in retained),
                            length, offset, omitted,
                        )
                        self.special.setdefault((alpha, cost), []).append(
                            item
                        )
                        if start == IDENTITY:
                            self.special_identity.setdefault(
                                cost, []
                            ).append(item)
                row_count += 1
        assert row_count == 3600
        assert set(self.identity) == set(range(1, 6))
        assert set(self.special_identity) == {1, 2, 3}

    def exists(self, cost, reset_target, hole_target, full_target,
               full_first=False):
        failed = set()
        nodes = 0

        def visit(alpha, classes, blocks, resets, holes, fulls,
                  run, cap, used_special):
            nonlocal nodes
            nodes += 1
            if (used_special and resets == reset_target
                    and holes == hole_target and fulls >= full_target):
                return True

            reset_left = reset_target - resets
            hole_left = hole_target - holes
            if (reset_left < 0 or hole_left < 2 * reset_left
                    or hole_left > 4 * reset_left):
                return False

            # Current segment, each future reset segment, and the future
            # special segment give a safe structural full-row upper bound.
            extra = cap - run + 3 * reset_left
            if not used_special:
                extra += 4
            reserved_classes = 5 * reset_left - hole_left
            if not used_special:
                reserved_classes += 5 - cost
            extra = min(
                extra,
                (120 - popcount(classes) - reserved_classes) // 5,
            )
            if fulls + extra < full_target:
                return False

            key = (
                alpha, classes, blocks, resets, holes, fulls,
                run, cap, used_special,
            )
            if key in failed:
                return False

            def try_reset():
                if resets == reset_target or run > 3:
                    return False
                for length in (3, 2, 1):
                    new_holes = holes + 5 - length
                    if new_holes > hole_target:
                        continue
                    for block, _, beta, mask, _ in self.rows.get(
                            (alpha, length), ()):
                        block_bit = 1 << block
                        if classes & mask or blocks & block_bit:
                            continue
                        if visit(
                            beta, classes | mask, blocks | block_bit,
                            resets + 1, new_holes, fulls, 0, 3,
                            used_special,
                        ):
                            return True
                return False

            def try_special():
                if used_special:
                    return False
                for item in self.special.get((alpha, cost), ()):
                    block, _, beta, mask, _, _, _ = item
                    block_bit = 1 << block
                    if classes & mask or blocks & block_bit:
                        continue
                    if visit(
                        beta, classes | mask, blocks | block_bit,
                        resets, holes, fulls, 0, 4, True,
                    ):
                        return True
                return False

            def try_full():
                if run == cap:
                    return False
                for block, _, beta, mask, _ in self.rows.get(
                        (alpha, 5), ()):
                    block_bit = 1 << block
                    if classes & mask or blocks & block_bit:
                        continue
                    if visit(
                        beta, classes | mask, blocks | block_bit,
                        resets, holes, fulls + 1, run + 1, cap,
                        used_special,
                    ):
                        return True
                return False

            attempts = (
                (try_full, try_special, try_reset)
                if full_first else
                (try_reset, try_special, try_full)
            )
            if any(attempt() for attempt in attempts):
                return True
            failed.add(key)
            return False

        starts = []
        for length in (1, 2, 3, 5):
            block, _, beta, mask, _ = self.identity[length]
            is_reset = length != 5
            starts.append((
                beta, mask, 1 << block, int(is_reset),
                5 - length if is_reset else 0,
                int(not is_reset), int(not is_reset),
                3 if is_reset else 4, False,
            ))
        for item in self.special_identity[cost]:
            block, _, beta, mask, _, _, _ = item
            starts.append((
                beta, mask, 1 << block, 0, 0, 0, 0, 4, True,
            ))
        if full_first:
            starts.sort(key=lambda row: -row[5])
        found = any(visit(*start) for start in starts)
        return found, nodes, len(failed)


def exact_frontier(search):
    maxima = {}
    audit = []
    for cost in range(1, 4):
        for resets in range((15 - cost) // 2 + 1):
            for holes in range(2 * resets, 4 * resets + 1):
                if cost + holes > 15:
                    continue
                class_bound = (
                    120 - (5 * resets - holes) - (5 - cost)
                ) // 5
                upper = min(class_bound, 3 * resets + 8)
                rejected_nodes = 0
                while True:
                    found, nodes, _ = search.exists(
                        cost, resets, holes, upper
                    )
                    if found:
                        break
                    rejected_nodes += nodes
                    upper -= 1
                found, lower_nodes, _ = search.exists(
                    cost, resets, holes, upper, full_first=True
                )
                assert found
                key = (cost, holes, resets)
                maxima[key] = upper
                audit.append((key, upper, rejected_nodes, lower_nodes))
    assert len(maxima) == 85
    return maxima, audit


def global_bounds(maxima):
    result = []
    for r in range(16):
        holes = 15 - r
        needed = 27 - r
        choices = []
        for key, fulls in maxima.items():
            cost, reset_holes, resets = key
            remaining = holes - cost - reset_holes
            if remaining < 0:
                continue
            value = (
                fulls + resets + 1 + COMPONENT_CAPACITY[remaining]
            )
            choices.append((value, key))
        if choices:
            best = max(value for value, _ in choices)
            keys = sorted(key for value, key in choices if value == best)
        else:
            best, keys = -1, []
        assert best < needed
        result.append({
            "r": r,
            "holes": holes,
            "required_components": needed,
            "defective_component_bound": best,
            "maximizing_keys": [list(key) for key in keys],
            "strict": True,
        })
    return result


def honest_rows():
    result = []
    for r in range(16):
        holes = 15 - r
        needed = 27 - r
        if holes:
            effective = holes - 1
            hidden_bound = max(
                COMPONENT_CAPACITY[left]
                + COMPONENT_CAPACITY[effective - left]
                for left in range(effective + 1)
            )
            assert hidden_bound < needed
            status = "hidden-different-block-strict-or-b0"
        else:
            effective = None
            hidden_bound = None
            status = "no-hole-b0-only"
        result.append({
            "r": r,
            "holes": holes,
            "required_components": needed,
            "effective_holes_if_hidden_elsewhere": effective,
            "two_trail_bound_if_hidden_elsewhere": hidden_bound,
            "status": status,
        })
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate",
        default="frontier_m3_b1_weighted_phase_certificate.json",
    )
    args = parser.parse_args()
    certificate_path = pathlib.Path(args.certificate)
    certificate = json.loads(certificate_path.read_text())
    assert certificate["format"] == (
        "frontier-m3-b1-weighted-phase-certificate-v1"
    )
    primary_path = HERE / "frontier_m3_b1_weighted_phase.py"
    assert certificate["source_sha256"] == hashlib.sha256(
        primary_path.read_bytes()
    ).hexdigest()
    assert tuple(certificate["ordinary_component_capacity"]) == (
        COMPONENT_CAPACITY[:16]
    )

    maxima, audit = exact_frontier(StringInteriorSearch())
    certified = {
        (
            row["special_cost"],
            row["ordinary_reset_holes"],
            row["ordinary_reset_count"],
        ): row["maximum_full_rows"]
        for row in certificate["frontier"]
    }
    if maxima != certified:
        raise ValueError("exact interior frontier mismatch")
    bounds = global_bounds(maxima)
    if certificate["global_bounds"] != bounds:
        raise ValueError("global bound mismatch")
    honest = honest_rows()
    if certificate["honest_row_reduction"] != honest:
        raise ValueError("honest-row reduction mismatch")

    reset_path = HERE / "reset_phase_capacity_certificate.json"
    reset = json.loads(reset_path.read_text())
    assert tuple(
        reset["one_trail_component_upper_by_holes_0_to_20"]
    ) == COMPONENT_CAPACITY
    base_path = HERE / "frontier_m3_sharp_pair_payload_certificate.json"
    base = json.loads(base_path.read_text())
    assert base["format"] == (
        "frontier-m3-sharp-pair-payload-certificate-v1"
    )
    assert base["solutions"] == 0
    dependencies = certificate["dependency_certificates"]
    assert dependencies == {
        "reset_phase_capacity_sha256": hashlib.sha256(
            reset_path.read_bytes()
        ).hexdigest(),
        "m3_b0_sha256": hashlib.sha256(
            base_path.read_bytes()
        ).hexdigest(),
        "m3_b0_format": base["format"],
        "m3_b0_solutions": 0,
    }
    assert certificate["strict_r"] == list(range(16))
    assert certificate["solutions"] == 0
    print(
        "M3_B1_WEIGHTED_PHASE_VERIFY_OK",
        "frontier_rows", len(maxima),
        "upper_node_sum", sum(row[2] for row in audit),
        "certificate_sha256",
        hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
        "verifier_sha256",
        hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
