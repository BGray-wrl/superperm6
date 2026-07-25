#!/usr/bin/env python3
"""Replay every independent finite checker used in the s(6)=872 proof."""

from __future__ import annotations

import os
import pathlib
import subprocess
import sys


HERE = pathlib.Path(__file__).resolve().parent

CHECKS = (
    ("clean 872 witness", "verify_superperm6_872_clean.py", "superperm6_872_clean.txt"),
    ("m=0 coarsening identities", "audit_m0_frontier_surgery.py"),
    ("full-block G lemma", "audit_f_blocks.py"),
    ("ordinary reset capacities", "verify_reset_phase_capacity.py"),
    ("universal m=1 low-hole bound", "verify_m1_low_hole_capacity.py"),
    ("m=2 sharp r=0 template", "verify_frontier_m2_r0_templates.py"),
    ("m=2 joined r=1,2 payload", "verify_frontier_m2_r12_joined_templates.py"),
    ("m=2 one-defect weighted bound", "verify_frontier_m2_b1_weighted_phase.py"),
    ("m=2 two-defect weighted bound", "verify_frontier_m2_b2_two_defect_phase.py"),
    ("m=2 topological rows", "verify_m2_topological_cotree_bounds.py"),
    ("m=3 sharp-pair payload", "verify_frontier_m3_sharp_pair_payload.py"),
    ("m=3 one-defect weighted bound", "verify_frontier_m3_b1_weighted_phase.py"),
    ("m=4 hidden-block payload", "verify_frontier_m4_r6_hidden_block.py"),
    ("115/55/151 arithmetic registry", "verify_frontier_registry.py"),
)


def main() -> int:
    if sys.flags.optimize:
        print(
            "SUPERPERM6_SOLUTION_VERIFY_FAILED",
            "Python assertions are disabled; rerun without -O/PYTHONOPTIMIZE",
            flush=True,
        )
        return 2
    environment = os.environ.copy()
    environment.pop("PYTHONOPTIMIZE", None)
    for number, (label, *arguments) in enumerate(CHECKS, 1):
        print(f"CHECK {number}/{len(CHECKS)} {label}", flush=True)
        command = [sys.executable, "-B", *arguments]
        result = subprocess.run(
            command, cwd=HERE, check=False, env=environment
        )
        if result.returncode:
            print("SUPERPERM6_SOLUTION_VERIFY_FAILED", label, flush=True)
            return result.returncode
    print("SUPERPERM6_SOLUTION_VERIFY_OK", "checks", len(CHECKS), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
