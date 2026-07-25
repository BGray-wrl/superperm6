#!/usr/bin/env python3
"""Independently scan and verify the clean length-872 witness."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import sys
from collections import Counter
from pathlib import Path


def main() -> None:
    if sys.flags.optimize:
        raise SystemExit(
            "verification requires Python assertions; rerun without "
            "-O/PYTHONOPTIMIZE"
        )
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "word",
        nargs="?",
        type=Path,
        default=Path(__file__).with_name("superperm6_872_clean.txt"),
    )
    parser.add_argument(
        "--different-from",
        type=Path,
        help="also assert that the word differs from this comparison file",
    )
    arguments = parser.parse_args()

    word = arguments.word.read_text(encoding="ascii").strip()
    expected = {"".join(p) for p in itertools.permutations("123456")}
    windows = [word[index : index + 6] for index in range(len(word) - 5)]
    permutation_windows = [
        window for window in windows if len(window) == 6 and set(window) == set("123456")
    ]
    observed = set(permutation_windows)

    assert len(word) == 872
    assert set(word) == set("123456")
    assert len(expected) == 720
    assert observed == expected
    assert not (expected - observed)

    comparison = "NONE"
    if arguments.different_from is not None:
        other = arguments.different_from.read_text(encoding="ascii").strip()
        assert word != other
        comparison = hashlib.sha256(other.encode("ascii")).hexdigest()

    multiplicities = Counter(permutation_windows)
    print(
        "SUPERPERM6_872_CLEAN_VERIFY_OK",
        "length",
        len(word),
        "covered",
        len(observed),
        "permutation_windows",
        len(permutation_windows),
        "max_window_multiplicity",
        max(multiplicities.values()),
        "word_sha256",
        hashlib.sha256(word.encode("ascii")).hexdigest(),
        "comparison_sha256",
        comparison,
    )


if __name__ == "__main__":
    main()
