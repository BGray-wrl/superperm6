#!/usr/bin/env python3
"""Exact dynamic reset-phase capacities and low-hole component bounds.

The search is on the 3,600 possible cyclic intervals of the 144 F-blocks.
It normalizes the first interval start to 012345, follows exact triple-label
compatibility, and rejects repeated F-blocks or rotation classes.  Failed
states are memoized only by future-relevant data.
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
GENERAL_CAPACITY_0_TO_8 = (4, 6, 8, 10, 12, 14, 16, 17, 18)


class CapacitySearch:
    def __init__(self):
        _, classes, self.candidates, _, _ = make_instance()
        assert len(classes) == 120 and len(self.candidates) == 3600
        triples = tuple(itertools.permutations(range(6), 3))
        triple_index = {triple: i for i, triple in enumerate(triples)}
        self.labels = []
        self.by_alpha_length = {
            (alpha, length): []
            for alpha in range(120) for length in (1, 2, 3, 4, 5)
        }
        self.identity_by_length = {}
        for index, candidate in enumerate(self.candidates):
            alpha = triple_index[candidate["states"][0][:3]]
            beta = triple_index[rotate(candidate["states"][-1], 5)[-3:]]
            self.labels.append((alpha, beta))
            length = len(candidate["states"])
            if length in (1, 2, 3, 4, 5):
                class_mask = sum(1 << value for value in candidate["covered"])
                row = (
                    index, beta, class_mask, 1 << candidate["block"], length
                )
                self.by_alpha_length[alpha, length].append(row)
                if candidate["states"][0] == IDENTITY:
                    assert length not in self.identity_by_length
                    self.identity_by_length[length] = row
        assert set(self.identity_by_length) == {1, 2, 3, 4, 5}
        assert all(len(rows) == 6
                   for rows in self.by_alpha_length.values())

    def path_lengths(self, witness):
        return [len(self.candidates[index]["states"]) for index in witness]

    def verify_witness(self, witness, reset_count, hole_total, target):
        assert witness
        blocks = set()
        classes = set()
        previous_beta = None
        resets = holes = fulls = 0
        for position, index in enumerate(witness):
            candidate = self.candidates[index]
            length = len(candidate["states"])
            assert length in (1, 2, 3, 4, 5)
            alpha, beta = self.labels[index]
            if position == 0:
                assert candidate["states"][0] == IDENTITY
            else:
                assert alpha == previous_beta
            assert candidate["block"] not in blocks
            assert not classes.intersection(candidate["covered"])
            blocks.add(candidate["block"])
            classes.update(candidate["covered"])
            if length == 5:
                fulls += 1
            elif length != 4:
                resets += 1
                holes += 5 - length
            previous_beta = beta
        assert resets == reset_count and fulls >= target
        if hole_total is not None:
            assert holes == hole_total
        return True

    def exists(self, reset_count, full_target, hole_total=None,
               reset_first=True):
        """Return an exact SAT/UNSAT result for one threshold query."""

        if reset_count < 0 or full_target < 0:
            raise ValueError("negative threshold parameter")
        if hole_total is not None and not (
                2 * reset_count <= hole_total <= 4 * reset_count):
            return {
                "found": False, "nodes": 0, "failed_states": 0,
                "witness": None,
            }
        failed = set()
        nodes = 0
        witness = None
        full_run_limit = 4 if reset_count == 0 else 3

        def visit(beta, class_mask, block_mask, resets, holes, fulls,
                  full_run, path):
            nonlocal nodes, witness
            nodes += 1
            if (resets == reset_count
                    and (hole_total is None or holes == hole_total)
                    and fulls >= full_target):
                witness = path
                return True

            remaining_resets = reset_count - resets
            if remaining_resets < 0:
                return False
            if hole_total is not None:
                if (holes + 2 * remaining_resets > hole_total
                        or holes + 4 * remaining_resets < hole_total):
                    return False
                remaining_reset_classes = (
                    5 * remaining_resets - (hole_total - holes)
                )
            else:
                remaining_reset_classes = remaining_resets

            # The audited end/reset phase lemma bounds all full segments by
            # three once at least one reset is required.  The x=0 full-only
            # case has the separately audited bound four.
            maximum_extra_fulls = (
                (full_run_limit - full_run)
                + full_run_limit * remaining_resets
            )
            remaining_classes = 120 - bin(class_mask).count("1")
            maximum_extra_fulls = min(
                maximum_extra_fulls,
                (remaining_classes - remaining_reset_classes) // 5,
            )
            if fulls + maximum_extra_fulls < full_target:
                return False

            key = (
                beta, class_mask, block_mask, resets, holes,
                fulls, full_run,
            )
            if key in failed:
                return False

            def try_reset_edges():
                if resets == reset_count:
                    return False
                for length in (3, 2, 1):
                    new_holes = holes + 5 - length
                    if hole_total is not None and new_holes > hole_total:
                        continue
                    for index, target, classes, block, _ in (
                            self.by_alpha_length[beta, length]):
                        if class_mask & classes or block_mask & block:
                            continue
                        if visit(
                            target, class_mask | classes, block_mask | block,
                            resets + 1, new_holes, fulls, 0,
                            path + (index,),
                        ):
                            return True
                return False

            def try_full_edges():
                if full_run == full_run_limit:
                    return False
                for index, target, classes, block, _ in (
                        self.by_alpha_length[beta, 5]):
                    if class_mask & classes or block_mask & block:
                        continue
                    if visit(
                        target, class_mask | classes, block_mask | block,
                        resets, holes, fulls + 1, full_run + 1,
                        path + (index,),
                    ):
                        return True
                return False

            attempts = (
                (try_reset_edges, try_full_edges) if reset_first
                else (try_full_edges, try_reset_edges)
            )
            if any(attempt() for attempt in attempts):
                return True
            failed.add(key)
            return False

        start_lengths = (1, 2, 3, 5) if reset_first else (5, 3, 2, 1)
        found = False
        for length in start_lengths:
            index, beta, classes, block, _ = self.identity_by_length[length]
            resets = int(length != 5)
            holes = 0 if length == 5 else 5 - length
            fulls = int(length == 5)
            if visit(
                beta, classes, block, resets, holes, fulls, fulls, (index,)
            ):
                found = True
                break
        if found:
            self.verify_witness(
                witness, reset_count, hole_total, full_target
            )
        return {
            "found": found,
            "nodes": nodes,
            "failed_states": len(failed),
            "witness": list(witness) if witness is not None else None,
            "witness_lengths": (
                self.path_lengths(witness) if witness is not None else None
            ),
        }

    def normalized_paths(self, lengths):
        """Small direct path audit used for the segment-length lemmas."""

        lengths = tuple(lengths)
        result = []

        def visit(position, beta, class_mask, block_mask, path):
            if position == len(lengths):
                result.append(path)
                return
            for index, target, classes, block, _ in (
                    self.by_alpha_length[beta, lengths[position]]):
                if class_mask & classes or block_mask & block:
                    continue
                visit(
                    position + 1, target, class_mask | classes,
                    block_mask | block, path + (index,),
                )

        first = self.identity_by_length[lengths[0]]
        index, beta, classes, block, _ = first
        visit(1, beta, classes, block, (index,))
        return tuple(result)


def general_capacity_certificate(search):
    # Re-audit the only structural pruning used in the dynamic search.
    segment = {
        "four_fulls": len(search.normalized_paths((5, 5, 5, 5))),
        "five_fulls": len(search.normalized_paths((5, 5, 5, 5, 5))),
        "four_before_reset": {},
        "four_after_reset": {},
    }
    assert segment["four_fulls"] > 0 and segment["five_fulls"] == 0
    for length in (1, 2, 3):
        before = len(search.normalized_paths((5, 5, 5, 5, length)))
        after = len(search.normalized_paths((length, 5, 5, 5, 5)))
        segment["four_before_reset"][str(length)] = before
        segment["four_after_reset"][str(length)] = after
        assert before == after == 0

    exact = []
    for reset_count, capacity in enumerate(GENERAL_CAPACITY_0_TO_8):
        upper = search.exists(reset_count, capacity + 1)
        assert not upper["found"]
        lower = search.exists(
            reset_count, capacity, reset_first=False
        )
        assert lower["found"]
        exact.append({
            "resets": reset_count,
            "capacity": capacity,
            "upper_query_nodes": upper["nodes"],
            "upper_query_failed_states": upper["failed_states"],
            "witness": lower["witness"],
            "witness_lengths": lower["witness_lengths"],
        })

    # For x>=9, class disjointness alone suffices for the requested bound:
    # x reset intervals use at least x classes and every full uses five.
    class_bounds = []
    for reset_count in (9, 10):
        maximum_fulls = (120 - reset_count) // 5
        assert maximum_fulls <= 2 * reset_count + 4
        class_bounds.append({
            "resets": reset_count,
            "class_count_upper": maximum_fulls,
            "required_upper": 2 * reset_count + 4,
        })
    return segment, exact, class_bounds


def weighted_low_hole_table(search):
    """Exact weighted capacities needed through twenty total holes."""

    table = []
    by_pair = {(0, 0): 4}
    table.append({
        "resets": 0, "reset_holes": 0, "capacity": 4,
        "upper_query_nodes": 0,
        "witness_lengths": [5, 5, 5, 5],
    })
    pairs = [
        (reset_count, holes)
        for reset_count in range(1, 8)
        for holes in range(2 * reset_count,
                           min(4 * reset_count, 20) + 1)
    ]
    pairs.extend((8, holes) for holes in range(16, 21))
    pairs.extend(((9, 18), (9, 19), (9, 20), (10, 20)))
    for reset_count, holes in pairs:
            class_bound = (120 - (5 * reset_count - holes)) // 5
            general_bound = (
                GENERAL_CAPACITY_0_TO_8[reset_count]
                if reset_count <= 8 else 2 * reset_count + 4
            )
            upper = min(general_bound, class_bound)
            capacity = None
            witness = None
            upper_nodes = 0
            while upper >= 0:
                result = search.exists(
                    reset_count, upper, hole_total=holes,
                    reset_first=False,
                )
                if result["found"]:
                    capacity = upper
                    witness = result
                    break
                upper_nodes += result["nodes"]
                upper -= 1
            assert capacity is not None
            by_pair[reset_count, holes] = capacity
            table.append({
                "resets": reset_count,
                "reset_holes": holes,
                "capacity": capacity,
                "upper_query_nodes": upper_nodes,
                "witness": witness["witness"],
                "witness_lengths": witness["witness_lengths"],
            })

    # Erasing J loop components leaves one of the audited reset/full trails.
    # With u total holes, J=u-H, so F+X+J <= c(X,H)+X+u-H.
    component_upper = []
    maximizing = []
    for total_holes in range(21):
        choices = []
        for (resets, reset_holes), capacity in by_pair.items():
            if reset_holes <= total_holes:
                value = capacity + resets + total_holes - reset_holes
                choices.append((value, resets, reset_holes, capacity))
        best = max(value for value, _, _, _ in choices)
        component_upper.append(best)
        maximizing.append({
            "exact": [
                {
                    "resets": resets,
                    "reset_holes": reset_holes,
                    "full_capacity": capacity,
                    "loops": total_holes - reset_holes,
                }
                for value, resets, reset_holes, capacity in choices
                if value == best
            ],
        })
    assert component_upper == [
        4, 5, 7, 8, 10, 11, 12, 13,
        14, 15, 16, 17, 19, 20, 22, 23,
        24, 25, 26, 27, 28,
    ]
    return table, component_upper, maximizing


def maximizing_template_audit(search):
    """Audit the unique c(6,14)=16 skeleton and every loop gap."""

    hits = []
    for segments in itertools.product(range(4), repeat=7):
        if sum(segments) != 16:
            continue
        for resets in itertools.product((1, 2, 3), repeat=6):
            if sum(5 - length for length in resets) != 14:
                continue
            lengths = []
            for full_count, reset_length in zip(segments, resets):
                lengths.extend([5] * full_count)
                lengths.append(reset_length)
            lengths.extend([5] * segments[-1])
            trails = search.normalized_paths(lengths)
            if trails:
                hits.append({
                    "full_segments": list(segments),
                    "reset_lengths": list(resets),
                    "lengths": lengths,
                    "normalized_trails": len(trails),
                })
    assert hits == [{
        "full_segments": [3, 2, 2, 2, 2, 2, 3],
        "reset_lengths": [3, 3, 2, 2, 3, 3],
        "lengths": [
            5, 5, 5, 3, 5, 5, 3, 5, 5, 2, 5,
            5, 2, 5, 5, 3, 5, 5, 3, 5, 5, 5,
        ],
        "normalized_trails": 2,
    }]
    base = tuple(hits[0]["lengths"])
    loop_gaps = [
        len(search.normalized_paths(base[:gap] + (4,) + base[gap:]))
        for gap in range(len(base) + 1)
    ]
    assert len(loop_gaps) == 23 and not any(loop_gaps)
    return {
        "maximizing_skeletons": hits,
        "loop_gap_counts": loop_gaps,
        "compatible_one_loop_insertions": sum(loop_gaps),
    }


def frontier_arithmetic(component_upper, maximizing, template_audit):
    m4 = []
    for r in range(21):
        holes = 20 - r
        components = 28 - r
        bound = component_upper[holes]
        if bound < components:
            eliminated = True
            reason = "weighted reset/full capacity"
        elif 0 <= r <= 5:
            assert bound == components
            assert maximizing[holes]["exact"] == [{
                "resets": 6,
                "reset_holes": 14,
                "full_capacity": 16,
                "loops": holes - 14,
            }]
            assert template_audit["compatible_one_loop_insertions"] == 0
            eliminated = True
            reason = "unique capacity template requires an impossible loop"
        else:
            eliminated = False
            reason = "loop-free c(6,14)=16 template requires joined expansion"
        m4.append({
            "r": r, "holes": holes, "components": components,
            "one_trail_component_upper": bound,
            "eliminated": eliminated,
            "reason": reason,
        })
    assert [row["r"] for row in m4 if row["eliminated"]] == [
        0, 1, 2, 3, 4, 5,
        7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
    ]

    # For m=3 the same local bounds are convolved over two trails.  These
    # rows meet, rather than violate, the relaxation; recording the equality
    # is useful for the next exact-template layer but is not an elimination.
    m3 = []
    for r in range(8):
        holes = 15 - r
        components = 27 - r
        bound = max(
            component_upper[left] + component_upper[holes - left]
            for left in range(holes + 1)
        )
        assert bound == components
        m3.append({
            "r": r, "holes": holes, "components": components,
            "two_trail_component_upper": bound,
            "eliminated": False,
        })
    return {"m3": m3, "m4": m4}


def run():
    search = CapacitySearch()
    segment, exact, class_bounds = general_capacity_certificate(search)
    weighted, component_upper, maximizing = weighted_low_hole_table(search)
    template_audit = maximizing_template_audit(search)
    arithmetic = frontier_arithmetic(
        component_upper, maximizing, template_audit
    )
    return {
        "format": "reset-phase-capacity-dp-v1",
        "candidate_count": len(search.candidates),
        "segment_audit": segment,
        "exact_general_capacities": exact,
        "class_count_bounds": class_bounds,
        "proved_bound": "c(x)<=2x+4 for 0<=x<=10",
        "weighted_capacity_table": weighted,
        "one_trail_component_upper_by_holes_0_to_20": component_upper,
        "one_trail_maximizers": maximizing,
        "maximizing_template_audit": template_audit,
        "frontier_arithmetic": arithmetic,
        "source_sha256": hashlib.sha256(
            pathlib.Path(__file__).read_bytes()
        ).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate")
    parser.add_argument(
        "--summary-only", action="store_true",
        help="suppress the JSON on stdout (the certificate is still written)",
    )
    args = parser.parse_args()
    result = run()
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.certificate:
        path = pathlib.Path(args.certificate)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(rendered)
    if not args.summary_only:
        print(rendered, end="")
    print(
        "RESET_PHASE_CAPACITY_DP_OK",
        "c0_to_c8",
        [row["capacity"] for row in result["exact_general_capacities"]],
        "m4_eliminated", [row["r"] for row in
                            result["frontier_arithmetic"]["m4"]
                            if row["eliminated"]],
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
