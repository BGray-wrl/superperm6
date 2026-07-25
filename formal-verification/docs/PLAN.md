# Completion plan: closing `no_realized_registry_candidate`

Goal: replace the single `sorry` (Superperm6/LowerBoundBoundary.lean) with a
proof, no new axioms beyond `native_decide`'s evaluator, `lake build` green.
Split (already proved in Section57Closure/BoundaryReduction.lean):
`M0CoverBridge` + `PositiveMElimination` ⟹ boundary closed.

## Verified context (do not re-derive)

- §2–§4 fully formalized: normalization, cheap cover (CheapCover.lean),
  orbit inequality (Orbit.lean), first-return A (FirstReturn.lean),
  touched F/A/T + Euler (PermutationMap.lean, Euler.lean), 152-case registry
  (Registry.lean, Structural.lean, Section4.lean).
- Row model + G lemma + P1 (Rows.lean); P2 + relabelling + CompatibleTrail
  (Section57Closure/ResetPhase.lean); proved-complete prescribed-word
  enumerator (FiniteTrailSearch.lean); m=0 finite side closed
  (M0Certificate.lean: `no_m0FullTrailCover`); m=0 route facts
  (M0Route.lean: A=1, T=F, exact block cover, mask disjointness).
- External audit (2026-07-22, this workspace): every finite table/search of
  the paper independently replicated in Python (scratchpad engine.py);
  worst-case exhaustion ~8.8e6 nodes (c(8,20) threshold); sharp joint
  searches (m2 r=0..2, m3 pairs, m4 skeleton/payload) all seconds-scale.
  Use these sizes to justify native_decide feasibility.

## Route facts needed by the bridge (all derivable, some to prove)

For a normalized light route, walking it: each vertex lies in one maximal
cost-1 run; run from start `s` is `s, R s, ..., R^[t-1] s`, `t =
runReturnTime s`; run end `e s = Rinv (A s)` where `A = runStartPerm`
(`nextRunStart`). Route edge out of `e s` has cost ≥ 2; if cost 2 then (by
normalization) destination is `N₂ (e s) = F (A s) = T`-image; if cost 3 the
destination is the next chain's first start and `d = 3` gives
`runMacroBeta s = alpha (next chain start)`; cost ≥ 4 breaks the path.
Chains = maximal T-runs of starts (breaks at holes and absent edges);
`chainStartSet` counts them (q). Faces = `touchedTPerm` cycles.

## New modules (dependency order)

1. `Superperm6/Surgery.lean` — ABSTRACT safe cyclic surgery, list-based.
   Items `I` (fintype), faces given as `faceNext : Equiv.Perm I` (its
   cycles), trails as `List (List I)` (all items partitioned, order =
   trail order), macroedges `al be : I → Triple`, hypothesis: within each
   trail consecutive items satisfy `be i = al (next item)`.
   Merge step: if `faceNext x = y ≠ x`, both survive, pick safe pair
   (exists_safe_cyclic_pair, Section5Core), replace the two items by one
   composite `z` with `al z = al x`, `be z = be y`, trails `P x S / Q y R ↦
   P z R, S, Q` (or `P x W y R ↦ P z R, W`). Induct on Σ(cycle sizes − 1):
   **Theorem (surgery)**: ∃ final system with one composite item per
   original face, each composite = the whole face read cyclically from some
   cut item `u` to `faceNext⁻¹ u` (record: chosen cut `cut : Faces → I`),
   `al = al (cut f)`, `be = be (pre-cut item)`, on ≤ p + (q − f) trails,
   compatibility preserved. Then: deleting any subset D of composites keeps
   compatibility on ≤ p + (q − f) + |D| trails (deletion lemma).
   All abstract — no route dependence. (Aristotle/codex candidate.)

2. `Superperm6/Chains.lean` — materialize chains from the route.
   `chainList c : List (RunStart route)` for `c : ChainStart` (T-iterates
   until break), first/last, `chainAlpha c = alpha (first).1`,
   `chainBeta c = runMacroBeta (last)`; the face permutation on chains
   (`chainFaceNext`): successor chain on the same T-cycle (through the
   gap); gap data: `gapHoles : ℕ` (holes between chain c and its face
   successor, = d with first hole `x`, `F^[d] x = first start of next
   chain`, all in one block — Section5Core hole-run lemma); trails: split
   route at cost-≥4 edges then at cost-3 edges → `routeTrails : List (List
   (ChainStart route))` with (i) partition of all chains, (ii) count ≤
   p₀ ≤ z.p (original path count ≤ frontier p), (iii) consecutive
   compatibility `chainBeta = chainAlpha ∘ next`. Also
   `chainComponent`: face ↦ quotient component; every component has ≥ 1
   face (existing surjection machinery).

3. `Section57Closure/M0Bridge.lean` — instantiate 1+2 with m=0 facts
   (T=F, no holes, faces = 24 blocks, q = 24+b chains, p+b = 5):
   composite item per block-face has `al/be` of the FULL row of its cut
   state (`gapComplementRow x 0`; d=0 always), rows = `fullRow`; build
   `M0FullTrailCover` (trails : List (List Perm6) of cut states).
   ⟹ `theorem m0CoverBridge : M0CoverBridge`. Milestone 1.

4. `Superperm6/Coarsen.lean` — general instance for positive m.
   `structure CoarsenedInstance` over (k τ u b : ℕ):
   rows : List MarkedRow (MarkedRow = Row + omitted position set), trails
   assignment as List (List MarkedRow) with: length ≤ τ, per-trail
   RowCompatible chain (on underlying rows), global pairwise distinct
   blocks + disjoint VISIBLE masks, rows count = k, Σ charge ≤ u
   (charge = 5 − length + #omitted), #omitted-runs ≤ b each strictly
   interior (≤ 2 per row, pattern (5.6) when 2), plus flags:
   `exactCharge : Σ charge + offHoles = u`, `offHoles = 0 ∨ offHoles ≥ 1`,
   and payload data when a = 0 ∧ marks = 0 ∧ offHoles = 0:
   `payloadBlocks : Finset (Finset Perm6)`, |payloadBlocks| = (M−k = r−a),
   disjoint from row blocks, every rotation class not visible in rows
   meets some payload block.  KEY simplification: payload needs NO tree
   structure — a class not visible has all its run starts in
   non-distinguished touched blocks; #those = M − k. (Selected states of a
   distinguished block are always visible because rows are full
   gap-complements.)
   **Bridge theorem**: RouteRealizesRegistryCandidate route hroute c ∧
   c.family.m ≠ 0 → Nonempty (CoarsenedInstance k τ u b …) with
   k = 24+m−r+a, τ = eta+1+b, u = 5m−r, b marks budget.
   Row per face: `gapComplementRow x d` (cut gap with d holes, first hole
   x; d=0 voluntary/artificial cut). Beta identity exists
   (gapComplementRow_beta_of_touchedT_predecessor); alpha is rfl.
   Visible mask = classes of SELECTED states in the interval; omitted =
   holes in interval (each hidden in-block gap = one strictly interior
   contiguous run — adjacency-to-retained-gap argument in the audit
   report). Off-block hidden gap holes are uncounted (offHoles).
   Mask disjointness across components: existing Section5Core lemmas.
   Choice of retained face per component: any (e.g. via
   `rotationComponentBlockRepresentative`); deletion lemma from Surgery.

5. `Section57Closure/SearchCore.lean` — efficient reflected search.
   Mirror Perm6 ↦ Fin 720 (or keep Perm6 but precompute class/block
   indices Fin 120/Fin 144 via native_decide-checked tables); rows as
   compact records; budget-constrained extension enumerator (branch over
   full/reset/loop/marked rows by remaining budgets) with COMPLETENESS
   proof in the style of FiniteTrailSearch.normalizedTrails_complete;
   relabelling normalization (first row start = 1). Joint multi-trail
   enumerator: sequence trails (trail 1 normalized; later trails start
   arbitrary — 720× factor only where needed, cf. Python engine timings).

6. `Section57Closure/Capacity.lean` — per-trail capacity theorems (each a
   native_decide emptiness + completeness wrapper): c(X,H) table rows
   needed; marked/two-mark caps; Φ(c,w,x) for c+w ≤ 15 strictly-interior
   (audit values: (7.5)-maxima 25,24,22,21,19,18,16,15,13,12 for r=0..9;
   (7.10)-maxima = paper's 26..8); one-single(v) ≤ B(v) for v ≤ 9.
   NOTE: strictly-interior Φ values close m2b1 at ALL r including 0,1,2
   (no endpoint-equality analysis needed) — audit verified.

7. `Section57Closure/SharpSlices.lean` — joint searches:
   m2 forest r=0,1,2 (histogram forcing arithmetic from c ≤ 4+2X caps +
   template joins + loop-insertion emptiness + r=2 payload over 16 covers);
   m3 forest r=0..7 (equality skeleta + pairs + payload r=4,7; loop
   insertions all empty per (7.9) audit); m4 r=0..6 (two skeleton trails,
   23-gap loop emptiness, r=6 six-block payload emptiness).
   Expected sizes: all ≤ minutes native per audit measurements.

8. `Section57Closure/Eliminations.lean` — per-family closure consuming 4–7:
   m1 via C4 (Consequences.C4 exists); reset family via N5 ≤ 4τ+2X;
   m2b1/(m2b2) via Φ/two-mark caps + composition + case split
   (offHoles ≥ 1 → u−1 reset bound; marks = 0 ∧ offHoles = 0 → forest
   instance at same (k,τ,u) — feeds forest theorems incl. payload at r=2);
   m2 topological via B convolutions ((7.7)/(7.8); single(v) ≤ B(v));
   m3b1 via (7.10) composition; loop-erasure lemma (removing loop rows
   preserves CompatibleTrail: loops have alpha = beta).

9. `Section57Closure/PositiveM.lean` — assemble PositiveMElimination by
   case analysis on (m,a,b,eta,g,h,r) via registryCases; then rewrite
   LowerBoundBoundary via no_realized_registry_candidate_of_split_boundary.
   Re-run AxiomAudit; update VERIFICATION_LEDGER.md.

## Numeric interfaces (from the audited engine — expected search outputs)

- (7.3) histograms r=0: (X,J,N5) ∈ {(5,0,21),(4,2,20)}; r=1: (4,1,20);
  r=2: (4,0,20) — forced by omega from N5 ≤ 12+2X, 2X+J ≤ u, k=N5+X+J.
- Templates: T2=(8 fulls,2 len-3 resets) unique normalized; T1, T0 unique;
  deficient variants unique each; second images 20/20/19/19; third 0.
- m2 r=2: 16 covers (trail1-normalized), none with 2-block payload cover.
- m3: equality-trail counts (7.9) = 1,0,1,0,1,0,0,2,2,20,28,10,4,0,2,0
  (loop-carrying complete trails included; counts at u=9,10,11 decompose
  16+4, 16+10+2, 10+0); pairs only r=4 (4) and r=7 (19); payload none.
- m4: exactly 2 normalized (16,6,14)-trails, both word (7.11)
  5553553552552553553555; 23 gaps, no loop insertion; 96 visible/22
  blocks/24 missing; no 6-block cover.

## Conventions

- Keep `lake build` green at every commit; WIP sorries only inside files
  not imported by Superperm6.lean/Section57Closure.lean until wired in.
- No new `axiom`s; native_decide allowed (existing policy, AxiomAudit).
- Toolchain: local elan at ./.elan/bin (PATH prefix), lake build.
- Git: local repo for checkpointing (no remote).
- Workers: log progress in WORKLOG.md (append-only, one line per commit).
