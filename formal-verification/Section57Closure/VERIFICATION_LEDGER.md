# Additive Section 5--7 verification ledger

> **Superseded snapshot (2026-07-22).**  This ledger records the state of this
> layer *before* the boundary was closed on 2026-07-23.  Everything it lists as
> verified is still verified, but the sections below on remaining obligations —
> `M0CoverBridge`, the positive-`m` bridge, and the multi-reset searches — were
> subsequently discharged in `M0Bridge.lean`, `PositiveM.lean`, `SearchCore.lean`,
> and `Capacity.lean`.  For the current state see `../VERIFICATION_LEDGER.md`
> section 2.  Kept as a record of the intermediate position.

## Fully verified in this layer

1. Value relabeling preserves row endpoints, distinguished blocks, visible
   rotation-class masks, pairwise disjointness, and compatible trails.
2. Pruning rule P2 holds in both orientations for reset lengths one, two, and
   three.
3. The declarative prescribed-length trail enumeration is complete.
4. The two-reset nine-full pattern is empty for every pair of reset lengths.
5. For an actual route structural object with `m=0`:
   - `r=a=0`, `M=k=24`, `q=24+b`, and `p+b=5`;
   - the chosen base starts exhaust all run starts;
   - `runStartPerm=id`;
   - the touched-hole type is empty;
   - `touchedAPerm=id` and `touchedTPerm=touchedFPerm`;
   - touched full-block masks cover all rotation classes and are pairwise
     disjoint across distinct touched blocks.
6. Any compatible all-full trail has at most four rows.
7. No abstract `M0FullTrailCover` with 24 rows and at most five trails exists.

The finite statements use `native_decide`; their axiom audit exposes only the
expected native-evaluation axioms and never `sorryAx`.

## Minimal remaining unverified statement

For `m=0`, the earliest honest boundary is `M0CoverBridge`: construct the
abstract 24-row/five-trail cover from an actual realized route.  Concretely,
this still requires a formal compression of the 720-vertex route into its 120
cost-one runs, identification of normalized cost-two links with cyclic `F`
intervals, the cost-three/high-cost macrotrail cover, and iterated safe cyclic
surgery.

Globally, the sole existing admission
`Superperm6.no_realized_registry_candidate` remains the minimal single lemma
because the `m>0` row/gap/payload bridge and the specialized finite
eliminations are not yet formally connected to actual routes.

## Audit findings

- No new counterexample or incorrect mathematical statement was found.
- The old ledger's statement that P2 is external is now superseded by
  `ResetPhase.lean`.
- The stronger local inequality `N₅ ≤ 4τ+2X` is **not** claimed here.
  P2 and the two-reset obstruction are now verified, but the exact searches
  for three through five resets (and the weighted/marked variants) remain
  outside Lean.
- The manuscript's `m=0` contradiction is now verified after an explicit
  `M0FullTrailCover` is available.  Producing that cover from the route is
  still the honest boundary; it has not been smuggled in as a mask-only
  assumption.

## What is required to finish

1. Prove `M0CoverBridge`, preferably by a route-indexed compression and a
   typed surgery invariant carrying endpoints, trail positions, and cyclic
   block intervals.
2. Define the analogous global retained-face object for `m>0`, including
   represented/off-block gaps and concealed forest payload.
3. Replace the remaining table searches by complete Lean computations or
   independently checked closure/LRAT certificates, with correspondence
   theorems from that global object.
4. Derive the eleven registry-family eliminations and replace the sole
   `sorry` in `LowerBoundBoundary.lean`.
