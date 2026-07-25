# Reproducibility supplement for `s(6) = 872`

This directory is a self-contained finite replay package for the paper *The
Exact Length of a Shortest Superpermutation on Six Symbols*.

## Environment

- Python 3.9.6
- `ortools==9.15.6755`
- assertions enabled: do not use `python -O` or `PYTHONOPTIMIZE`

Install the pinned external dependency in an isolated environment, then
validate the package contents:

```sh
shasum -a 256 -c SHA256SUMS
```

## Upper bound

Regenerate the witness from the definitions, compare it byte-for-byte, and
scan every length-six window:

```sh
python3 -B construct_872_clean.py --output /tmp/superperm6_872.txt
cmp /tmp/superperm6_872.txt superperm6_872_clean.txt
python3 -B verify_superperm6_872_clean.py superperm6_872_clean.txt
```

The expected constructor terminator is:

```text
CONSTRUCT_872_CLEAN_OK
```

The scanner checks length 872 and set equality with all 720 permutations. It
also reports 720 permutation windows and maximum multiplicity one; complete
coverage, not uniqueness, is the upper-bound premise.

## Lower bound and coverage join

Run all fourteen authoritative checks:

```sh
python3 -B verify_superperm6_solution.py
```

The expected terminator is:

```text
SUPERPERM6_SOLUTION_VERIFY_OK checks 14
```

The master reconstructs and joins 115 cheap profiles, 55 frontier profiles,
21 defect-four families, and all 152 family/parameter cases. It stops on the
first failing check. No timeout or solver `UNKNOWN` result is a proof premise.

## Package scope

`superperm6_replay_manifest.txt` lists the exact 40-file runtime closure for
the master. The additional Python files regenerate the sharp M2--M4 JSON
records, and `construct_872_clean.py` regenerates the witness. The full
workspace's exploratory searches and multi-gigabyte obsolete certificates
are intentionally excluded.

An isolated replay of the 40-file closure on Darwin ARM64 took 347.90 seconds
wall time (342.07 user, 5.03 system). The isolated constructor and scanner
took 8.81 seconds. Timings are informational only.

The JSON files are deterministic enumeration records, not LRAT proof logs.
The readable verifier programs reconstruct the mathematically specified row,
phase, mask, template, and payload spaces; some share the published interval
model and are not claimed to be formally independent specifications.
