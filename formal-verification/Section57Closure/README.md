# Section 5--7 closure layer

This directory is an additive, isolated Lean development over the established
`Superperm6` library.  It advances the verification boundary without changing
or assuming the existing admitted theorem.

## Newly closed facts

### Finite row model

- `ResetPhase.lean` formalizes simultaneous symbol relabeling of rows and
  proves both orientations of pruning rule P2: an ordinary reset row cannot
  touch four consecutive full rows.  The verified full-successor theorem
  reduces the computation to 720 reset starts times three reset lengths after
  normalizing the full-row start.
- `FiniteTrailSearch.lean` defines a declarative length-word enumerator and
  proves it complete for every compatible trail normalized at its first row.
  It then verifies the two-reset obstruction
  `555 r 555 s 555` for all nine pairs of reset lengths.  Thus these finite
  results are connected to the mathematical `Row`, endpoint, block, and class
  definitions; they are not assertions about the old JSON summaries.

### Hole-free route slice

- `M0Route.lean` starts with an actual `RouteStructuralCounts` object and
  proves that `m=0` forces `r=a=0`, `M=k=24`, `q=24+b`, and the exact
  trail budget `p+b=5`, as well as exactly one run start in each rotation
  class, no touched holes, the concrete `A=id`, and the concrete `T=F`.
- The full masks of all touched blocks cover all 120 rotation classes, and
  distinct touched blocks have disjoint full masks in this slice.
- `M0Certificate.lean` proves that every compatible full-row trail has at
  most four rows and therefore that a 24-row cover by at most five trails is
  impossible.

No result above depends on the project's admitted
`Superperm6.no_realized_registry_candidate`.

## Exact remaining boundary

The existing global lower-bound admission remains necessary: positive-hole
families still require the global retained-row/gap/payload bridge and verified
capacity/template/payload exclusions.

For the `m=0` slice alone, the residual obligation is now exactly
`M0CoverBridge` in `BoundaryReduction.lean`:

```lean
def M0CoverBridge : Prop :=
  ∀ route hroute c,
    RouteRealizesRegistryCandidate route hroute c →
    c.family.m.val = 0 → Nonempty M0FullTrailCover
```

This statement contains only the route-to-macrotrail construction and safe
cyclic coarsening.  Its route-side consequences and its finite contradiction
are fully verified on opposite sides.  `BoundaryReduction.lean` also records
the exact split between this bridge and the remaining positive-`m`
elimination, without admitting either statement.

The commands below were rerun on 2026-07-22.  Exact results and the distinction
between Lean proofs and executable corroboration are recorded in
`../../audits/lean-search-audit-2026-07-22.md`.

## Reproduce

From `formal-verification`:

```sh
export ELAN_HOME="$PWD/.elan"
./.elan/bin/lake build
./.elan/bin/lake env lean AxiomAudit.lean
./.elan/bin/lake env lean Section57Closure/AxiomAudit.lean
rg -n '^[[:space:]]*sorry[[:space:]]*$' --glob '*.lean' .
```

The last command must still report only the deliberately unchanged line in
`Superperm6/LowerBoundBoundary.lean`.
