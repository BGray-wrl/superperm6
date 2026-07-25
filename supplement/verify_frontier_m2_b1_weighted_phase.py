#!/usr/bin/env python3
"""Independent string verifier for the m=2,a=0,b=1 weighted certificate."""

from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import pathlib
import subprocess
import sys

from verify_reset_phase_lemma import (
    F,
    IDENTITY,
    canonical_rotation,
    instance,
)


class StringWeightedModel:
    def __init__(self):
        self.by_alpha = instance()
        permutations = (
            "".join(symbols)
            for symbols in itertools.permutations("012345")
        )
        class_names = sorted({canonical_rotation(word)
                              for word in permutations})
        self.class_index = {
            name: index for index, name in enumerate(class_names)
        }
        self.ordered_classes = {}
        self.rows = []
        for group in self.by_alpha.values():
            for row in group:
                block, start, length, alpha, _, classes = row
                assert alpha == start[:3]
                state = start
                ordered = []
                for _ in range(length):
                    ordered.append(
                        self.class_index[canonical_rotation(state)]
                    )
                    state = F(state)
                assert len(set(ordered)) == length
                assert set(ordered) == classes
                self.ordered_classes[row] = tuple(ordered)
                self.rows.append(row)
        assert len(self.rows) == 3600
        self.queries = 0
        self.nodes = 0

    def selected_classes(self, row, token):
        length, omitted_start, omitted_count = token
        if row[2] != length:
            return None
        ordered = self.ordered_classes[row]
        if omitted_count == 0:
            return row[5]
        if (omitted_start < 0
                or omitted_start + omitted_count > len(ordered)):
            return None
        retained = (
            ordered[:omitted_start]
            + ordered[omitted_start + omitted_count:]
        )
        if not retained:
            return None
        return frozenset(retained)

    def exists(self, tokens):
        self.queries += 1

        def visit(position, alpha, classes, blocks):
            self.nodes += 1
            if position == len(tokens):
                return True
            for row in self.by_alpha.get(alpha, ()):
                selected = self.selected_classes(row, tokens[position])
                if selected is None:
                    continue
                if row[0] in blocks or selected & classes:
                    continue
                if visit(
                    position + 1,
                    row[4],
                    classes | selected,
                    blocks | {row[0]},
                ):
                    return True
            return False

        for row in self.rows:
            if row[1] != IDENTITY:
                continue
            selected = self.selected_classes(row, tokens[0])
            if selected is None:
                continue
            if visit(1, row[4], selected, {row[0]}):
                return True
        return False

    def count_paths(self, tokens):
        count = 0

        def visit(position, alpha, classes, blocks):
            nonlocal count
            if position == len(tokens):
                count += 1
                return
            for row in self.by_alpha.get(alpha, ()):
                selected = self.selected_classes(row, tokens[position])
                if selected is None:
                    continue
                if row[0] in blocks or selected & classes:
                    continue
                visit(
                    position + 1,
                    row[4],
                    classes | selected,
                    blocks | {row[0]},
                )

        for row in self.rows:
            if row[1] != IDENTITY:
                continue
            selected = self.selected_classes(row, tokens[0])
            if selected is not None:
                visit(1, row[4], selected, {row[0]})
        return count


def make_tokens(segments, disruptors):
    result = []
    for full_count, disruptor in zip(segments, disruptors):
        result.extend([(5, 0, 0)] * full_count)
        result.append(disruptor)
    result.extend([(5, 0, 0)] * segments[-1])
    return tuple(result)


def string_frontier(model, special_type, reset_filter):
    special_length, omitted_count = special_type
    special_cost = 5 - special_length + omitted_count
    maxima = {}
    segment_options = {}
    max_resets = (10 - special_cost) // 2
    for reset_count in range(max_resets + 1):
        if reset_filter >= 0 and reset_count != reset_filter:
            continue
        for reset_lengths in itertools.product((1, 2, 3), repeat=reset_count):
            reset_cost = sum(5 - value for value in reset_lengths)
            if special_cost + reset_cost > 10:
                continue
            key = (special_cost, reset_cost, reset_count)
            maxima.setdefault(key, -1)
            for special_position in range(reset_count + 1):
                raw = [(value, 0, 0) for value in reset_lengths]
                raw.insert(special_position, None)
                for omitted_start in range(
                        special_length - omitted_count + 1):
                    special = (special_length, omitted_start, omitted_count)
                    disruptors = tuple(
                        special if token is None else token for token in raw
                    )
                    caps = []
                    for segment in range(reset_count + 2):
                        adjacent = disruptors[
                            max(0, segment - 1):
                            min(len(disruptors), segment + 1)
                        ]
                        reset_adjacent = any(
                            token[2] == 0 and token[0] <= 3
                            for token in adjacent
                        )
                        caps.append(3 if reset_adjacent else 4)
                    caps = tuple(caps)
                    if caps not in segment_options:
                        options = itertools.product(*(
                            range(cap + 1) for cap in caps
                        ))
                        segment_options[caps] = tuple(sorted(
                            options, key=sum, reverse=True
                        ))
                    for segments in segment_options[caps]:
                        full_count = sum(segments)
                        if full_count <= maxima[key]:
                            continue
                        if model.exists(make_tokens(segments, disruptors)):
                            maxima[key] = full_count
    assert all(value >= 0 for value in maxima.values())
    return maxima


def worker_payload(length, omitted, resets):
    model = StringWeightedModel()
    maxima = string_frontier(model, (length, omitted), resets)
    return {
        "frontier": [
            {"key": list(key), "maximum": maxima[key]}
            for key in sorted(maxima)
        ]
    }


def parallel_frontier():
    specs = [
        (2, 1, -1),
        (3, 1, -1), (3, 2, -1),
        (4, 1, -1), (4, 2, -1), (4, 3, -1),
        (5, 2, -1), (5, 3, -1), (5, 4, -1),
    ]
    specs.extend((5, 1, resets) for resets in range(5))
    maxima = {}
    for length, omitted, resets in specs:
        command = [
            sys.executable,
            "-B",
            str(pathlib.Path(__file__).resolve()),
            "--worker",
            str(length), str(omitted), str(resets),
        ]
        completed = subprocess.run(
            command, check=True, capture_output=True, text=True
        )
        payload = json.loads(completed.stdout)
        for row in payload["frontier"]:
            key = tuple(row["key"])
            maxima[key] = max(maxima.get(key, -1), row["maximum"])
    return maxima


def global_bounds(maxima):
    result = []
    for r in range(11):
        holes = 10 - r
        needed = 26 - r
        best = -1
        keys = []
        for key, full in maxima.items():
            cost, reset_cost, reset_count = key
            remaining = holes - cost - reset_cost
            if remaining < 0:
                continue
            bound = full + 9 + reset_count + (3 * remaining) // 2
            if bound > best:
                best, keys = bound, [key]
            elif bound == best:
                keys.append(key)
        if holes == 0:
            assert best == -1
            status = "vacuous-no-hole"
        elif best < needed:
            status = "strictly-eliminated"
        else:
            assert r in (0, 1) and best == needed
            status = "sharp-endpoint-audit-required"
        result.append({
            "r": r,
            "holes": holes,
            "required_components": needed,
            "defective_row_component_bound": best,
            "maximizing_keys": [list(key) for key in sorted(keys)],
            "status": status,
        })
    return result


def sharp_endpoint_audit(model, maxima, bounds):
    keys = {
        tuple(key)
        for row in bounds
        if row["status"] == "sharp-endpoint-audit-required"
        for key in row["maximizing_keys"]
    }
    cases = []
    total_trails = 0
    interior = 0
    for key in sorted(keys):
        cost, reset_cost, reset_count = key
        full_target = maxima[key]
        configurations = 0
        trails = 0
        offsets = collections.Counter()
        for length in range(2, 6):
            for omitted in range(1, length):
                if 5 - length + omitted != cost:
                    continue
                for reset_lengths in itertools.product(
                        (1, 2, 3), repeat=reset_count):
                    if sum(5 - value for value in reset_lengths) != reset_cost:
                        continue
                    for position in range(reset_count + 1):
                        raw = [(value, 0, 0) for value in reset_lengths]
                        raw.insert(position, None)
                        for start in range(length - omitted + 1):
                            special = (length, start, omitted)
                            disruptors = tuple(
                                special if token is None else token
                                for token in raw
                            )
                            caps = []
                            for segment in range(reset_count + 2):
                                adjacent = disruptors[
                                    max(0, segment - 1):
                                    min(len(disruptors), segment + 1)
                                ]
                                caps.append(3 if any(
                                    token[2] == 0 and token[0] <= 3
                                    for token in adjacent
                                ) else 4)
                            for segments in itertools.product(*(
                                    range(cap + 1) for cap in caps)):
                                if sum(segments) != full_target:
                                    continue
                                count = model.count_paths(
                                    make_tokens(segments, disruptors)
                                )
                                if not count:
                                    continue
                                configurations += 1
                                trails += count
                                offsets[(length, start, omitted)] += count
                                if start > 0 and start + omitted < length:
                                    interior += count
        assert configurations and trails
        total_trails += trails
        cases.append({
            "key": list(key),
            "maximum_full_rows": full_target,
            "sharp_configurations": configurations,
            "normalized_trails": trails,
            "omission_offsets": [
                {
                    "special_length": offset[0],
                    "omitted_start": offset[1],
                    "omitted_count": offset[2],
                    "trails": count,
                }
                for offset, count in sorted(offsets.items())
            ],
        })
    assert interior == 0
    return {
        "equality_keys": len(keys),
        "cases": cases,
        "normalized_trails": total_trails,
        "structurally_valid_interior_omissions": interior,
        "solutions": 0,
    }


def honest_rows():
    result = []
    for r in range(11):
        holes = 10 - r
        components = 26 - r
        bound = 12 + (3 * holes) // 2
        if r >= 3:
            assert components > bound
            hidden_bound = None
            status = "reset-bound-contradiction"
        else:
            hidden_bound = 12 + (3 * (holes - 1)) // 2
            assert components > hidden_bound
            status = "no-hidden-hole-reduces-to-b0-certificate"
        result.append({
            "r": r,
            "holes": holes,
            "components": components,
            "reset_bound_with_all_holes": bound,
            "reset_bound_with_one_hidden_hole": hidden_bound,
            "status": status,
        })
    return result


def recompute():
    maxima = parallel_frontier()
    bounds = global_bounds(maxima)
    sharp = sharp_endpoint_audit(StringWeightedModel(), maxima, bounds)
    return maxima, bounds, sharp, honest_rows()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--certificate", default="frontier_m2_b1_weighted_phase_certificate.json"
    )
    parser.add_argument("--worker", nargs=3, type=int)
    args = parser.parse_args()
    if args.worker is not None:
        print(json.dumps(worker_payload(*args.worker), sort_keys=True))
        return 0
    certificate_path = pathlib.Path(args.certificate)
    certificate = json.loads(certificate_path.read_text())
    if certificate.get("format") != (
            "frontier-m2-b1-weighted-phase-certificate-v1"):
        raise ValueError("unexpected certificate format")
    maxima, bounds, sharp, honest = recompute()
    certified_maxima = {
        (
            row["special_cost"],
            row["ordinary_reset_cost"],
            row["ordinary_reset_count"],
        ): row["maximum_full_rows"]
        for row in certificate["frontier"]
    }
    if maxima != certified_maxima:
        raise ValueError("weighted frontier mismatch")
    for key, value in (
        ("global_bounds", bounds),
        ("sharp_endpoint_audit", sharp),
        ("honest_row_reduction", honest),
    ):
        if certificate.get(key) != value:
            raise ValueError(key + " mismatch")

    # Independently rerun the two already-certified honest-base searches.
    from verify_frontier_m2_r0_templates import recompute as verify_r0
    from verify_frontier_m2_r12_joined_templates import recompute as verify_r12
    assert verify_r0()["solutions"] == 0
    assert verify_r12()["solutions"] == 0
    assert certificate.get("solutions") == 0
    print(
        "M2_B1_WEIGHTED_PHASE_VERIFY_OK",
        "certificate_sha256",
        hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
        "verifier_sha256",
        hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
