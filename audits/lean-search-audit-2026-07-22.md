# Verification audit: 2026-07-22

This is the reproducibility record for the additive Section 5--7 closure
layer.  It distinguishes kernel-checked Lean results from the manuscript's
independent executable evidence.

## Lean build and axiom audit

From `formal-verification`, with `ELAN_HOME` set to the checked-out `.elan`
directory:

```sh
./.elan/bin/lake build
./.elan/bin/lake env lean AxiomAudit.lean
./.elan/bin/lake env lean Section57Closure/AxiomAudit.lean
rg -n '^[[:space:]]*sorry([[:space:]]|$)' --glob '*.lean' .
```

Results:

- the full build completed successfully: 8,502 jobs;
- every declaration printed by `Section57Closure/AxiomAudit.lean` is free of
  `sorryAx`;
- finite results expose their theorem-specific `native_decide` axioms, plus
  the ordinary `propext`, `Classical.choice`, and `Quot.sound` dependencies;
- the repository-wide search reports exactly one admission,
  `Superperm6/LowerBoundBoundary.lean:25`;
- the existing audit confirms that precisely the old global registry
  elimination and its downstream lower-bound/main-theorem chain inherit that
  `sorryAx`.

## Independent executable replay

From `paper/ancillary`:

```sh
shasum -a 256 -c SHA256SUMS
python3 -B construct_872_clean.py --output /tmp/superperm6_872-section57-audit.txt
cmp /tmp/superperm6_872-section57-audit.txt superperm6_872_clean.txt
python3 -B verify_superperm6_872_clean.py superperm6_872_clean.txt
python3 -B verify_superperm6_solution.py
```

Results:

- every entry in `SHA256SUMS` passed;
- the regenerated witness matched byte-for-byte;
- the witness scanner reported length 872, all 720 permutations, 720
  permutation windows, maximum multiplicity one, and content SHA-256
  `3ae234b6820a8734d1d2f342d7599b535292c344f553fd0ef8ab07448044979c`;
- the lower-bound replay passed all fourteen stages and terminated with
  `SUPERPERM6_SOLUTION_VERIFY_OK checks 14`.

The Python result is strong independent corroboration but is not imported as
a Lean proof.  Its JSON summaries remain enumeration records rather than
independently checkable LRAT-style certificates, so they do not close the
global Lean admission.

In particular, replay check 2 validates endpoint identities, the abstract
safe-pair combinatorics, exact-cover counts and symmetries, and the possible
cost-two/three route graphs.  It does not construct the ordered macrotrail
cover from an arbitrary Lean `RouteStructuralCounts` object.  Therefore it
corroborates but does not prove `M0CoverBridge`.
