# Spec: Section57Closure/M0Bridge.lean — prove M0CoverBridge

Target: `theorem m0CoverBridge : M0CoverBridge` (statement in
Section57Closure/BoundaryReduction.lean), i.e. from
`RouteRealizesRegistryCandidate route hroute c` with `c.family.m.val = 0`,
produce `Nonempty M0FullTrailCover` (Section57Closure/M0Certificate.lean).
Then `no_realized_m0_candidate_of_bridge m0CoverBridge` closes the m=0
slice. No sorry, no new axioms.

## Ingredients (ALL already proved)

- Unpack the realization: `hnormal`, `hweight`, counts `z` with
  `z.m = 0`; M0Route.lean gives: `m0_r_eq_zero`, `m0_M_eq_twentyFour`,
  `m0_k_eq_twentyFour`, `m0_q_eq_twentyFour_add_b`, `m0_p_add_b_eq_five`,
  `m0_all_touched_selected` (no holes), `m0_touchedAPerm_eq_one`,
  `m0_touchedTPerm_eq_touchedFPerm`,
  `m0_distinct_touchedBlocks_disjoint_fullClassMasks`,
  `m0_runStarts_eq_of_same_rClass`.
- Chains layer (Superperm6/Chains.lean, ChainTrails.lean): `chainRunStarts`,
  `chainAlpha/chainBeta`, `routeChainTrails` with `chainTrails_partition`,
  `chainTrails_compat` (consecutive chains satisfy
  `chainBeta c = chainAlpha c'`), `chainTrails_count`
  (`routeChainTrails.length ≤ highCostCount route + 1`), `chainFaceNext`
  (Equiv.Perm (ChainStart route)) with `faces_eq_T_cycles`, `chains_card`,
  gap data: `gapLen`, `gapFirstHole_is_hole_of_pos` (so m=0 ⇒ every
  `gapLen = 0` — derive `m0_gapLen_eq_zero` from `m0_all_touched_selected`),
  `gap_zero_faceNext_eq_touchedT_last`, `gapComplementRow_start_eq_faceNext`,
  `gapComplementRow_alpha_eq_chainAlpha`, `gapComplementRow_beta_eq_chainBeta`.
- Surgery (Superperm6/Surgery.lean): `surgery_final` over
  `α := ChainStart route`, `A := chainAlpha`, `B := chainBeta`,
  `faces :=` the cycles of `chainFaceNext` as lists (build a
  `List (List (ChainStart route))` of cycle lists — one rotation per
  cycle; nonempty, flatten Nodup and complete), `trails₀ :=
  routeChainTrails.map (List.map (fun c => [c]))`. Hypotheses: flatten
  perm of singletons from `chainTrails_partition`; per-trail chains from
  `chainTrails_compat` (transported through the singleton-arc `ArcCompatible`).

## Assembly

1. Cycle lists for a permutation: implement a small reusable helper
   (this will be reused by the general bridge — put it in
   Superperm6/Surgery.lean addendum or a new small file
   Superperm6/CycleLists.lean): for `σ : Equiv.Perm β` on a Fintype,
   produce `cycles : List (List β)` with: every cycle nonempty, flatten
   Nodup, every element in exactly one cycle, each cycle list =
   `[x, σ x, σ² x, …]` for its length = cycle length (so consecutive
   elements are σ-steps and the last steps back to the head).
   Mathlib's `Equiv.Perm.cycleFactorsFinset` / `Finset.toList` or
   orbit-based construction — any correct packaging. Needed conclusions:
   (a) partition; (b) within a cycle list, `l[i+1] = σ l[i]`;
   (c) `σ (last) = head`; (d) number of cycles = `permCycleCount σ`
   (definition in PermutationMap.lean) or at least a bijection to
   T-cycles via `faces_eq_T_cycles` + `chains_card` to get
   `faces.length = 24` and `faces.flatten.length = z.q = 24 + z.b` in the
   m=0 case.
2. Apply `surgery_final`: get `trails'`, `finalArcs`,
   `trails'.length ≤ trails₀.length + (q − 24)`. Bound
   `trails₀.length = routeChainTrails.length ≤ highCostCount + 1 = p₀`.
   Relate `p₀ ≤ z.p`: `highCostCount route = x.p − 1` with `x.p ≤ z.p`
   comes from the profile extraction (Structural.lean sets `z.p = pFront ≥
   x.p`; the equations `highCostCount route = x.p − 1` are in
   `cheap_cover_profile_of_weight_at_most_865`; NOTE
   routeStructuralCounts_of_weight_at_most_865 is an existence statement —
   you may need to re-run `cheap_cover_profile_of_weight_at_most_865
   hroute hweight` directly to get the profile x and its equations, then
   `z.p ≥ x.p` is NOT available from z alone: instead avoid z.p entirely:
   from z: `m0_p_add_b_eq_five z hm : z.p + z.b = 5`; and prove
   independently `x.p + (z.q − 24) ≤ z.p + z.b = 5`… careful: z.b = z.q −
   24 (m0_q_eq_twentyFour_add_b) and merges = q − 24 where q =
   faces.flatten.length = #chains = (chainStartSet route).card = z.q via
   `chains_card` + `z.chainStart_card`. For the trail budget you need
   `p₀ + (z.q − 24) ≤ 5`, i.e. `p₀ ≤ z.p` — hmm z.p is the LIFTED p.
   SAFE ROUTE: do not use z.p at all. Use
   `cheap_cover_profile_of_weight_at_most_865 hroute hweight` to obtain
   profile x with `highCostCount route = x.p − 1`, `loss ≤ 149`, i.e.
   `x.r + x.q + x.p ≤ 29`, plus `runStart_card/chainStart_card` equations
   tying x.r = z.r = 0 and x.q = z.q (both counted by the same route
   quantities — z.runStart_card and the x equations give
   `600 − x.r = costOneCount = 600 − z.r` hence x.r = z.r, similarly
   x.q = z.q via chainStartSet_card…; then m=0: z.r = 0, and the orbit
   inequality (`route_profile_orbit_inequality`) gives x.r + x.q ≥ 24 +
   ceil…: with r=0: q ≥ 24; then x.p ≤ 29 − x.q = 29 − q; merges = q − 24;
   p₀ + merges ≤ (x.p) + q − 24 ≤ 29 − q + q − 24 = 5. CLEAN — no z.p.)
3. Rows: map each final arc `arc` (rotation of a face) to the state
   `w : Perm6` := (head of the head-chain of arc).1 … precisely: let u :=
   arc.head (a ChainStart); the M0 row start is the state of
   `(chainRunStarts u).head`, i.e. `u.1.1`? — u : ChainStart route is a
   subtype of Perm6 (check Orbit.lean: ChainStart := ↥(chainStartSet
   route), and chains start at that state). The row is `fullRow u.1`?
   CHECK against gapComplementRow_alpha_eq_chainAlpha /
   _beta_eq_chainBeta: the arc's macroedge is (chainAlpha u, chainBeta v)
   with v = arc.getLast; v's face-successor is u (rotation property +
   `gap_F_iterate_eq_faceNext`); with `gapLen v = 0` the complement row =
   full row starting at the faceNext head state = u's head state = u.1.
   So define `M0FullTrailCover.trails := trails'.map (List.map (fun arc =>
   (arc.head _).1))` : List (List Perm6).
   - `compatible`: for each mapped trail, `CompatibleTrail (trail.map
     fullRow)`: IsChain part: consecutive arcs a₁ (last v₁, head u₁), a₂
     (head u₂): ArcCompatible gives chainBeta v₁ = chainAlpha u₂; row
     endpoints: `(fullRow u₁.1).beta = chainBeta v₁` by
     gapComplementRow_beta_eq_chainBeta at v₁ (its faceNext = u₁, gapLen
     0) — wait: beta of the row for arc a₁ must equal chainBeta v₁ ✓ this
     is exactly `gapComplementRow_beta_eq_chainBeta`, and `alpha (fullRow
     u₂.1).start = chainAlpha u₂` by gapComplementRow_alpha (or rfl:
     alpha u₂.1 = chainAlpha u₂ by `chainAlpha_eq_head`). Then RowCompatible ✓.
     Pairwise RowDisjoint part: rows in one trail are full rows of
     DISTINCT faces; distinct faces ⇒ distinct touched blocks (m=0 faces
     = F-cycles = blocks: face of arc ↦ block of its head state; distinct
     final arcs have distinct faces by Forall₂+faces nodup) ⇒
     `Row.block` distinct (fullRow block = fBlock start;
     `fullRow_classMask_eq_fullClassMask` in M0Certificate/ResetPhase…)
     and masks disjoint by
     `m0_distinct_touchedBlocks_disjoint_fullClassMasks`.
     (Needs: head state's fBlock = the face's block: chains of one T=F
     cycle lie in one block: `gap_holes_stay_in_one_block`-style or
     directly: m=0, T=F: the T-cycle IS the F-orbit = block.)
   - `rowCount`: trails'.flatten.length = faces.length = 24 via
     `faces_eq_T_cycles`, `m0_touchedTPerm_eq_touchedFPerm`,
     `touchedFPerm_cycleCount`, `m0_M_eq_twentyFour`.
   - `trailCount ≤ 5`: step 2.
4. `theorem m0CoverBridge : M0CoverBridge` assembling 1–3, and
   `theorem no_realized_m0_candidate :` the corollary via
   `no_realized_m0_candidate_of_bridge`.

## Notes

- If `surgery_final`'s exact hypothesis shapes (hperm as List.Perm of
  singleton lists etc.) are awkward, add small adapter lemmas in this
  file, do not modify Surgery.lean.
- The cycle-list helper (step 1) should be general (arbitrary
  `Equiv.Perm β` on a DecidableEq Fintype) — the positive-m bridge will
  reuse it. Suggested lemma names: `permCycleLists σ`,
  `permCycleLists_partition`, `permCycleLists_step`,
  `permCycleLists_wrap`, `permCycleLists_length_eq_cycleCount`.
- Build: `PATH=$PWD/.elan/bin:$PATH lake build Section57Closure.M0Bridge`.
