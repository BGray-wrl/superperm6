# The exact length of a shortest superpermutation on six symbols

A superpermutation on six symbols is a word over `{1,…,6}` containing all
`720` permutations as contiguous factors.  This repository contains a proof
that the shortest such word has length **872**, settling the smallest
previously unknown value of the superpermutation length function.

The upper bound is a single explicit word.  The lower bound — no word of
length 871 or less contains all 720 permutations — assumes no symmetry,
palindromicity, or special structure on the hypothetical word.

**Both bounds are formally verified in Lean 4 over mathlib.**  The development
contains no `sorry` and declares no axioms of its own; `main_theorem` depends
only on `propext`, `Classical.choice`, `Quot.sound`, and the theorem-specific
evaluation axioms that `native_decide` emits for the finite computations.

## Independent review

[Alok Singh](https://alok.github.io) has read and believes the Lean code to be
a correct formalization.  The scope and trust-boundary qualification for that
assessment are recorded in
[`audits/alok-singh-formalization-review.md`](audits/alok-singh-formalization-review.md).

## Layout

| path | what |
|---|---|
| `paper/` | the manuscript (18 pp), a 7-page auditable synopsis, and a 1-page note |
| `formal-verification/` | the Lean 4 development — the trust base for the result |
| `formal-verification/blueprint/` | the Verso Blueprint statement and proof-dependency site |
| `supplement/` | a Python suite (55 files) that independently replays every finite claim |
| `audits/` | adversarial audit records for the paper, the synopsis, and the finite searches |

## Checking it

**Read it.** Start with `paper/superperm6-synopsis.pdf`.  It carries the full
logical skeleton and maps every step to the Lean theorem that discharges it,
and is meant to be checkable in an afternoon.

**Verify the Lean proof.** Install [`elan`](https://github.com/leanprover/elan),
then from `formal-verification/`:

```sh
lake exe cache get      # optional: prebuilt mathlib oleans, saves a long build
lake build
lake -q lean AxiomAudit.lean
lake build Section57Closure.AxiomAudit
```

The build runs about 8500 jobs.  The two audit files print the axiom set of
each headline theorem; none contains `sorryAx`.  See
`formal-verification/VERIFICATION_LEDGER.md` for the claim-by-claim account.

**Browse the proof Blueprint.** From `formal-verification/`:

```sh
lake exe vbp build
lake exe vbp check
```

The generated dependency graph, progress summary, and review record are in
`_out/site/html-multi/index.html`.

**Replay the finite claims independently.** From `supplement/` with Python 3.9
and `ortools==9.15.6755`, assertions enabled:

```sh
shasum -a 256 -c SHA256SUMS
python3 -B verify_superperm6_solution.py     # ~6 min, ends: SUPERPERM6_SOLUTION_VERIFY_OK checks 14
python3 -B verify_superperm6_872_clean.py superperm6_872_clean.txt
```

This suite predates the formalization and is corroboration only — it is not
part of the trust base for the theorem.

`supplement/SHA256SUMS` is the frozen digest published with the paper and is
reproduced here byte-for-byte.  Three modules (`residual_868_sat.py`,
`residual_868_split_sat.py`, `residual_869_m2_r0_sat.py`) were added because
the frozen package imported them without shipping them, which left most of the
JSON producer scripts unrunnable; they are covered by
`supplement/SHA256SUMS.added`.  `SHA256SUMS` at the repository root covers
every file here.

## The witness

`supplement/superperm6_872_clean.txt` is the 872-symbol word, SHA-256
`a4196968add89027c9bcafe1d0330985de47acf41f623891ffade4fa4d1a9b34`.  It is a reconstruction produced by
`construct_872_clean.py` from the rotation and insertion maps, not a stored
copy of Houston's 2014 word, and is bytewise distinct from it.

## Provenance

This repository was extracted from a much larger exploratory workspace by a
script (`package-release.sh`) that stayed behind in it.  What was left behind
was search code, superseded drafts, and multi-gigabyte enumeration dumps;
nothing the paper or the formalization depends on.  The Lean development's own
commit history also remains in that workspace.

## License

Code — the Lean development, the Python supplement, and the build tooling — is
under the [MIT License](LICENSE).  The paper and its companion documents in
`paper/` are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
(see `paper/LICENSE`).
