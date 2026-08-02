# Superpermutation-six formal verification

An isolated Lean 4.30.0 / mathlib 4.30.0 development that formalizes the
proof of `s(6) = 872` given in `paper/superperm6.tex`.  It independently
audits the mathematics: no result of the manuscript's Python supplement is
imported as an axiom.

## Status — complete

Both bounds are verified end to end.  The top-level result is

```lean
Superperm6.main_theorem
```

- **Zero `sorry`.**  A project-wide grep finds no `sorry` term.
- **Zero hand-written axioms.**  The development declares none of its own.
- `main_theorem` depends only on `propext`, `Classical.choice`, `Quot.sound`,
  and the theorem-specific evaluation axioms that `native_decide` emits for
  the finite computations.

The former boundary declaration `no_realized_registry_candidate` — admitted
in earlier revisions — was proved on 2026-07-23 from two pillars:
`Section57Closure.m0CoverBridge` (the hole-free surgery bridge) and
`Section57Closure.positiveMElimination` (the positive-`m` elimination, whose
bridge half is `coarsen_bridge_cases` and whose finite half is the
proved-complete mirror search layer plus the certified capacity tables).
See `VERIFICATION_LEDGER.md` §2 for the claim-by-claim account.

Beyond the Lean kernel the trust base is exactly one thing: the
`native_decide` evaluator and code generator used for the finite
enumerations.  `AxiomAudit.lean` exposes those per-theorem axioms.

## Proof Blueprint

The `blueprint/` library connects the mathematical statement to the compiled
Lean declarations and renders the upper bound, lower-bound reduction, trust
boundary, and independent review as a dependency graph.  Generate and check
the HTML site with:

```sh
lake exe vbp build
lake exe vbp check
```

The generated entry point is `_out/site/html-multi/index.html`; generated
output is intentionally ignored by Git.

## Reproduce

Install [`elan`](https://github.com/leanprover/elan); it reads
`lean-toolchain` and fetches Lean 4.30.0 automatically.  From this directory:

```sh
lake exe cache get      # optional: prebuilt mathlib oleans, saves a long build
lake build
lake -q lean AxiomAudit.lean
lake build Section57Closure.AxiomAudit
grep -rn '\bsorry\b' --include='*.lean' Superperm6 Section57Closure *.lean
```

`lake build` runs about 8500 jobs.  Both audit files exit 0 and print, for
every listed theorem, an axiom set containing no `sorryAx`.  The grep is
expected to print nothing at all.

## Source layout

Library `Superperm6` — the main development:

- `Basic`, `Path`, `Normalization`, `CheapCover` — exact route model and
  normalized cheap-cover extraction.
- `Orbit`, `GraphRank`, `Frontier` — quotient graph, the orbit inequality,
  and the frontier lift.
- `Euler` — the generic permutation-map Euler formula, proved by permutation
  signs for parity and finite-dimensional linear algebra for the face bound.
- `FirstReturn`, `PermutationMap` — the concrete route permutations `F`, `A`,
  `T = F·A`, with their cycle and component counts.
- `Structural`, `Registry`, `Section4` — the complete route-to-152-case
  reduction.
- `Rows`, `Section5Core` — verified finite row definitions and the
  distinguished-row / surgery core.
- `Surgery`, `CycleLists`, `Chains`, `ChainTrails` — abstract safe cyclic
  surgery and the route-side chain materialization.
- `Coarsen`, `CoarsenAux`, `CoarsenAccounting`, `CoarsenBridge` — the
  cyclic-interval coarsening bridge and its retained-arc accounting.
- `Consequences` — arithmetic consequences of the capacity tables.
- `Witness` — the verified 872-symbol upper-bound witness.
- `LowerBoundBoundary`, `Main` — assembly of the lower bound and
  `main_theorem`.

Library `Section57Closure` — the finite side:

- `SearchCoreData`, `SearchCore` — the mirror search layer and its
  completeness chain.
- `Capacity`, `CapacityChecks` — all 61 `c(X,H)` entries, `trail_rows_le_B`,
  the 85 `Φ` caps, two-mark caps, and phase 7.4.
- `SharpSlices` — certified m=2/3/4 forest profile, join, loop, and payload
  searches.
- `ResetPhase`, `FiniteTrailSearch`, `BoundaryReduction`, `M0Bridge`,
  `M0Certificate`, `M0Route` — the hole-free contradiction.
- `Eliminations`, `PositiveM` — the per-family eliminations joined over all
  152 registry cases.

`docs/` holds the module specifications written
while the development was being built, and `WORKLOG.md` is its dated log.
They record intent and history, not the final state — some describe work that
was still open when they were written — and nothing depends on them.

## Relationship to the Python supplement

The Python supplement shipped alongside the paper replays every finite claim
of the proof and terminates with a single success line.  Every count it
produces agrees with the corresponding Lean theorem.  It predates the
formalization and is independent corroboration only — it is **not** part of
the trust base for `main_theorem`.
