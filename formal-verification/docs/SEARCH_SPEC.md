# Spec: Section57Closure/SearchCore.lean + Capacity.lean

Promote the validated Probe mirror (Probe/MirrorCore.lean,
Probe/MirrorSearch.lean — read them first; timings and design in the
probe report were: medium query 0.2 s, deep c(6,14) threshold 51–56 s
native_decide) into a *proved-complete* search layer, then certify the
per-trail capacity tables. No sorry, no new axioms; native_decide freely.

## SearchCore.lean

1. Mirror data (adapt from Probe/MirrorCore.lean): state codes, class
   codes (Fin 120 / < 120), block codes (Fin 144), triple codes, row
   records with Nat bitmasks, precomputed successor tables. Keep the
   probe's agreement anchors as theorems tying mirror relations to the
   Row model: beta/alpha agreement (all 3600 rows / 720 starts),
   classCode R-invariance, blockCode F-invariance, and
   mirror-disjoint ⟺ RowDisjoint on alpha-matched pairs. Add the marked
   extension: for each row and each strictly-interior contiguous omitted
   run (and the (5.6) double pattern), a marked-row record with visible
   bitmask and charge (5 − length + omitted); agreement with
   Superperm6/Coarsen.lean's MarkedRow.visibleMask / charge /
   MarkedDisjoint / MarkedCompatible (native_decide over the finite
   family — total marked variants ≈ 3600·(≤7) — keep the check sharded
   into several native_decide lemmas if one is slow).

2. Enumerator with a COMPLETENESS THEOREM (this is the point of the
   module). Recommended: level-by-level extension like
   FiniteTrailSearch.extendTrails but over mirror states carrying
   (lastTripleCode, usedClassMask, usedBlockMask, budget counters), with
   branching over row kinds allowed by remaining budgets (fulls, resets
   by weight, loops, marked variants); trails normalized (first row
   start = state code of 1). Completeness in the exact style of
   normalizedTrails_complete: every Row/MarkedRow-model
   CompatibleTrail/(IsChain MarkedCompatible ∧ Pairwise MarkedDisjoint)
   list whose first start is 1 and whose budget profile matches appears
   in (equivalently: is counted by) the enumeration. State it against
   the REAL model predicates from ResetPhase.lean and Coarsen.lean, via
   an explicit encode : MarkedRow → MirrorMarkedRow with encode-faithful
   lemmas (native_decide). Then the consumer-facing emptiness schema:
   if the mirror enumeration for a budget profile is empty and a model
   trail with that profile existed, contradiction; package as
   `no_trail_of_mirror_empty` lemmas parameterized by the budget tuple.
   Performance: the enumeration must share prefixes across length words
   (single DFS/BFS over budgets, NOT per-word biUnion) — this is what
   made the probe fast; a Finset-of-states BFS by level with dedup, or
   fueled DFS returning a count/list, both fine — pick what you can
   prove complete. Fuel: rows ≤ 30 per trail suffices (budgets bound
   trail length ≤ fulls+X+J+marks; make fuel a parameter with a
   sufficiency lemma).

3. Relabelling closure: universal statements over ALL trails (not just
   normalized) via the relabelPerm machinery
   (compatibleTrail_map_relabel_iff, ResetPhase) — provide the marked
   analogue: relabelling preserves MarkedCompatible/MarkedDisjoint,
   visibleMask maps by image, charge invariant (native_decide or by the
   existing permWord_relabel lemmas).

## Capacity.lean — certified tables (each: witness + exhausted threshold)

Consumer statements shaped for Eliminations (universal, relabelling
already applied):
- `cTable_entry (X H c)`: for each (X,H,c) in Superperm6.Consequences.cTable
  (61 entries): (a) no trail of fulls+resets only, X resets of total
  weight H, with ≥ c+1 full rows; (b) a witness with exactly c fulls
  exists (native_decide nonempty on the enumeration). Then lift
  `Consequences.B` to a theorem: B is a true upper bound:
  `B_bound : any loop-free trail with X resets weight H has fulls ≤
  (max over table)…` — the exact packaging Eliminations needs is:
  `trail_rows_le_B : (rows on ONE trail, resets/loops/fulls, total
  charge v ≤ 20) → rows.length ≤ B v` proved from the table facts +
  the free-loop relaxation argument (loops contribute charge ≥ 1 each;
  loop-erasure via Superperm6.Coarsen.isChain_filter_of_bridge keeps a
  loop-free trail; then fulls ≤ c(X,H) with X,H read off the erased
  trail; rows = fulls + X + loops; arithmetic: c(X,H)+X+(v−H) ≤ B v by
  B_reconstructed_from_cTable — CAREFUL: need (X,H) to land in the
  table: prove the side fact that any loop-free trail's (X,H) with
  H ≤ 20, 2X ≤ H ≤ 4X (weights 2..4 per reset) and X ≤ 10 is either in
  the table or has fulls ≤ 4+2X ≤ table-derived bound; the table covers
  exactly the feasible (X,H) with H ≤ 20 per the audit — for H > 20 or
  beyond, charge v ≤ 20 forbids. X ≥ 9 rows exist in the table.)
- Marked caps for the weighted families, as threshold facts:
  `phi_cap (c w x φ)`: no trail with ONE marked row of charge c
  (strictly interior), x ordinary resets total weight w, loop-free,
  with ≥ φ+1 fulls — for all (c,w,x) with c+w ≤ 15, φ = the audited
  Φ values; store the audited Φ table as a `def phiTable : List (ℕ×ℕ×ℕ×ℕ)`
  and verify all entries by one grouped native_decide per stratum.
  IMPORTANT: obtain the exact audited values by RUNNING the Python
  oracle first: `python3 /private/tmp/claude-501/-Users-benjamingrayzel-sandbox-open-math-attempts-superpermutation-six-isolated-codex/37f576ab-6869-47ff-a5bd-feefdbdff24b/scratchpad/check_marked.py phi 15`
  writes phi_15.json (already exists at
  .../scratchpad/phi_15.json — read it). If a Lean search disagrees
  with the oracle value, STOP and report the discrepancy (do not
  silently adopt either).
- `single_le_B (v ≤ 9)`, two-mark caps (audited (7.6)-strict values
  4,5,7,8,10,11,12,13,14 for v=2..10): same pattern (≤ these values).
- `phase74`: with x length-3 resets only: fulls ≤ [4,6,8,8,10,10].x
  (and c(x,·) ≤ 4+2x for x ≤ 5 as a corollary of cTable rows).

Numeric ground truth for every query is in PLAN.md ("Numeric
interfaces") and the scratchpad oracle; every threshold you run must
match it. Keep per-query native_decide ≤ ~60 s; shard big groups.

## Build & hygiene

`PATH=$PWD/.elan/bin:$PATH lake build Section57Closure.SearchCore
Section57Closure.Capacity`. Another process may hold the lake lock —
wait 60 s and retry on lock errors. Do not modify existing committed
files (Probe/ may be COPIED from, not edited). Commit only your new
files + WORKLOG.md line. If total build time for Capacity exceeds ~25
minutes, split into Capacity1/Capacity2 modules. Report every theorem
name and any value discrepancy in your final summary.
