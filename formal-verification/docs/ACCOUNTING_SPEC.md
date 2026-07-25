# Proof plan: retained_arc_accounting_outcome (CoarsenBridge.lean:368)

Goal: for the prepared coarsening of a RetainedArcSystem, establish
`AccountingOutcome (5m − r) b (r − a)`: one of
(i) totalCharge ≤ u ∧ 1 ≤ totalRuns ≤ b;
(ii) 0 < b ∧ totalCharge ≤ u − 1 ∧ totalRuns ≤ b;
(iii) totalCharge = u ∧ all rows unmarked ∧ ForestPayload (r − a).

## The mathematical argument (complete; formalize as stated)

Setup. Rows are `chainMarkedRow (arcLast arc)` for the k retained arcs;
row of arc with last chain v: underlying row = gapComplementRow at v's
gap (length 5 − gapLen v, block B_v := the block of gapFirstHole v /
faceNext head), omitted = interval positions whose state is unselected.
Charge = gapLen v + #omitted.

A. Ownership of holes. Define for a touched hole h its OWNING CHAIN
`holeChain h`: iterate touchedTPerm from h; the first selected state is
the head of a unique chain c (chain heads are exactly the selected
states whose T-predecessor is not a selected chain-interior…; existing:
gap machinery in ChainTrails — `gapChainStart_eq_chainFaceNext`,
`gap_F_iterate_eq_gapRunStart`). Facts:
- A1 (existence/uniqueness): every hole h has a unique owning chain c
  with h = (F^[j]) (gapFirstHole (chainFacePrev c)) for a unique
  j < gapLen (chainFacePrev c) — equivalently: the gap holes of chain w
  are exactly { (F^[j]) (gapFirstHole w) | j < gapLen w } and these sets
  PARTITION all touched holes as w ranges over chains. Existing pieces:
  `gapFirstHole_is_hole_of_pos`, `gap_holes_stay_in_one_block`,
  `gapLen_le_four`, `no_chain_return_before_gap_end`,
  `chainReturnTime_eq_length_add_gapLen`. Counting alternative (often
  easier in Lean): Σ over chains of gapLen = #TouchedHole = 5m − r
  (via `touchedHole_card` and a bijection built from T-orbit
  decomposition: each T-cycle's states = chain run-starts + gap holes;
  faces_eq_T_cycles). If the pointwise partition is painful, the
  bridge only NEEDS: (P1) Σ_{chains w} gapLen w = u; (P2) the gap-hole
  sets are pairwise disjoint; (P3) each gap-hole set ⊆ holes. P2+P3 with
  Σ = u forces the partition — derive membership facts from cardinality.

B. Separation. Gap-hole runs are maximal F-runs bounded by selected
states: F⁻¹(gapFirstHole w) is selected (it equals
(runStartPerm (chainLast (facePrev))) state — `gapFirstHole_eq_F_A` +
F-order-5) and F^[gapLen w] (gapFirstHole w) is selected (the successor
head — `gap_F_iterate_eq_faceNext`). Hence two DISTINCT chains' gap
runs inside one block are disjoint and non-adjacent.

C. Row-charge decomposition. For retained arc with last chain v:
- the cut gap = gap of chain (arcHead) = gap after v (wrap property:
  chainFaceNext v = arcHead): its holes are the removed run — exactly
  gapLen v holes, all in B_v, NOT in the interval;
- omitted positions ↔ holes in B_v ∩ interval, i.e. holes of B_v not in
  the cut run. Each omitted hole's owning gap is a NON-cut gap whose
  run lies wholly inside the interval (by B: its run avoids the cut run,
  both maximal; contiguity in the 5-cycle minus one arc keeps it one
  contiguous omitted run). Consequently:
  - C1: each row's omitted set = disjoint union of full gap runs of
    in-block non-cut gaps; omissionRuns row = number of such gaps
    (uses MarkedRow.omissionRuns counting first-elements of runs; match
    with maximal-run structure via B; a finite-check lemma over Fin 5
    subsets may shortcut: for omitted ⊆ interior arising as a union of
    ≤2 separated arcs, omissionRuns = number of arcs — native_decide).
- C2 (charge into holes): the map (row, counted hole) → TouchedHole is
  injective across rows: cut holes and omitted holes of row R live in
  B_R; blocks distinct across rows (already proved); within a row the
  cut run and interval are disjoint. Hence totalCharge ≤ u.

D. Hidden gaps. Gaps of chains = q; cut gaps = k (one per retained arc:
the arcHead's gap; distinct arcs have distinct heads in distinct
components); hidden = the rest: #hidden = q − k = b (z.q_eq). The
omission-run ↦ owning-gap map (C1) is injective INTO the hidden gaps
(a cut gap of row R is never omitted in R — it is the removed run —
and never appears in another row — blocks distinct). Hence
totalRuns ≤ b always.

E. Trichotomy. Case on positive-length hidden gaps (gapLen > 0):
- none: every hole is owned by a cut gap (A + gapLen w = 0 for hidden
  w). Then omitted = ∅ for every row (an omitted hole would be owned by
  an in-block non-cut gap, which would be hidden positive), and
  totalCharge = Σ gapLen (arcLast) = Σ over cut gaps = all holes = u.
  ForestPayload: see F. → case (iii).
- some hidden w with gapLen w > 0 and its block B_w is the block of a
  retained row: its run lies in that row's interval (B, C) ⇒ that row
  has ≥1 omitted ⇒ totalRuns ≥ 1 → case (i) with C2's charge bound.
- some hidden w positive with B_w NOT a retained block: its ≥1 holes
  are never counted by any row charge (C2's injection lands only in
  retained blocks) ⇒ totalCharge ≤ u − 1; and b ≥ 1 (hidden gap
  exists) → case (ii).
(If both kinds occur, either branch suffices — pick the off-block one
first: case on ∃ off-block positive hidden, then on ∃ in-block.)

F. ForestPayload (zero-positive-hidden case). payloadBlocks :=
touchedBlocks minus the k retained blocks; card = M − k = r − a
(structural_payload_block_count exists). Cover: class C invisible in
all rows: C meets runStartSet (`rotation_class_meets_runStartSet`);
that start s is selected; if fBlock s.1 = a retained block B_R then s
is a state of B_R; s selected ⇒ s not a hole ⇒ its position is in the
interval (cut run is holes) and not omitted (omitted are unselected) ⇒
class visible — contradiction. So fBlock s.1 ∈ payloadBlocks with
s.1 ∈ C ∩ block ✓. (This argument does NOT need the zero-hidden case —
prove ForestPayload unconditionally if convenient and use it in (iii).)

## Engineering notes

- You MAY edit Superperm6/CoarsenBridge.lean (replace the sorry) and
  add lemmas to Superperm6/CoarsenAux.lean or a new
  Superperm6/CoarsenAccounting.lean. Do not weaken any existing
  statement; do not touch other files.
- Prefer cardinality-style arguments (sums over trails.flatten,
  Finset.card of hole sets) over pointwise orbit chasing where
  possible; the A-partition via Σ gapLen = u (P1–P3) is likely the
  workhorse. For P1: relate chainReturnTime = chain length + gapLen
  (`chainReturnTime_eq_length_add_gapLen`) and sum over a face's
  chains = T-cycle length; Σ over faces of cycle lengths = #touched
  states = 5M; Σ chain lengths = #run starts = 120 + r; hence
  Σ gapLen = 5M − 120 − r = 5m − r = u. CLEAN — use this.
- For E's in-block/off-block case split, "B_w is a retained block" is
  decidable over the finite list of rows.
- Numeric side conditions (u ≥ 1 in case ii etc.): all follow from the
  case hypotheses (a positive gap has ≥ 1 hole ⇒ u ≥ 1).
- Build: PATH=$PWD/.elan/bin:$PATH lake build Superperm6.CoarsenBridge.
  Lake lock: wait 60 s, retry. Zero sorries at the end. Commit with a
  WORKLOG.md line.
