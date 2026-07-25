# Spec: Superperm6/Chains.lean — materialize chains and trails from a route

Imports: Superperm6.Section4 (and transitively CheapCover, FirstReturn,
PermutationMap, Orbit). Route hypotheses throughout: `hroute :
IsHamiltonianRoute route`, `hnormal : IsNormalizedRoute route`.

## Facts to establish (names indicative)

Let `A := runStartPerm route` (first-return map on `RunStart route`),
`t s := runReturnTime route s`, run end `runEnd s := Rinv ((A s).1)`
(equivalently `(R^[t s − 1]) s.1` — prove the equivalence
`runEnd_eq_iterate`).

1. `run_is_route_segment`: for every `s : RunStart route`, the list
   `[s.1, R s.1, …, (R^[t s − 1]) s.1]` is an infix of `route`, its edges
   all cost 1, and the route edge leaving `runEnd s` (if any) has cost ≥ 2.
   (Assemble from FirstReturn.lean: `idxOf_rotationPerm6_pow_before_return`,
   `runReturnTime_spec/min`; may re-prove locally in whatever form is
   easiest — only the consequences below are consumed.)

2. Chain successor. If the route edge leaving `runEnd s` has cost 2, its
   destination is `N₂ (runEnd s) = F (A s).1` (normalization,
   `normalized_cost_two_successor` + `N₂_eq_F_R`), which is a `RunStart`
   (`rotation_successor_runStart_of_cost_two` area), and equals the
   touched-T image: `(touchedTPerm route (runStartTouchedState route s)).1`.
   Name: `cost_two_step_is_T`.

3. Chain lists. For `c : ChainStart route` define
   `chainRunStarts c : List (RunStart route)` — successive run starts
   linked by cost-2 route edges (recursion on route position or on a
   fuel/measure; each step strictly increases route idxOf). Prove:
   - nonempty, head = c as RunStart;
   - consecutive elements are T-steps (item 2);
   - the last element `chainLast c` has route-exit cost ≠ 2 (≥ 3 or route
     end);
   - every RunStart appears in exactly one chain
     (`chains_partition_runStarts`).

4. Macroedges. `chainAlpha c := alpha (chainRunStarts c).head!.1` and
   `chainBeta c := runMacroBeta route (chainLast c)`
   (= last-3 of word of `runEnd (chainLast c)` — provide
   `chainBeta_eq_last3`).

5. Trails of chains. Define `routeChainTrails : List (List (ChainStart
   route))`: split the chain sequence (in route order) at breaks where the
   route edge leaving `runEnd (chainLast c)` has cost ≥ 4 or the route
   ends. Prove:
   - `chainTrails_partition`: every ChainStart occurs exactly once in the
     flatten;
   - `chainTrails_compat`: within a trail, consecutive chains c, c'
     satisfy `chainBeta c = chainAlpha c'`.  [Reason: the connecting edge
     has cost exactly 3; `d x y = 3` iff last-3 of x = first-3 of y —
     derive from the `d` definition; the destination of a cost-3 edge out
     of a run end is the next run start AND next chain start.]
   - `chainTrails_count`: `routeChainTrails.length ≤ highCostCount route + 1`
     (breaks only at cost-≥4 edges).

6. Face structure. `chainFaceNext : Equiv.Perm (ChainStart route)` — the
   successor chain on the same touchedTPerm-cycle: from `chainLast c`,
   follow T through the (possibly empty) hole run to the next selected
   start, which begins the next chain… Concretely: `T (chainLast c)` is
   either selected (voluntary gap, d=0) or a hole; iterate T through holes
   (hole run lemma, Section5Core) until the first selected state `w`; `w`
   is a chain start? — NO, w is a RunStart; the chain CONTAINING w as its
   FIRST element is the face successor. Prove `w` is the head of its chain:
   w's route in-edge is not cost-2… careful: w selected with T-predecessor
   a hole or a chain-末 with absent edge — either way w is not a cost-2
   destination in the route? NOT automatic: w could be entered by a cost-2
   edge from a different chain… no: w's T-predecessor is unique
   (T is a bijection); a cost-2 route edge into w must come from
   `T⁻¹ w`'s run end (item 2 applied backwards: cost-2 edges into w come
   only from `Rinv w`… d x w = 2 with x = run end means w = N₂ x =
   F (R x); so x = Rinv (Finv w) is determined: x's run's start s has
   A s = Finv… i.e. s = T⁻¹-ish). Provide
   `chain_head_iff_T_pred_not_cost2edge` in whatever form lets the face
   successor be well-defined and a permutation (injectivity via T
   bijectivity and uniqueness of hole runs).
   Record per face-gap: `gapLen c : ℕ` (number of holes crossed, ≤ 4) and
   `gapFirstHole c : Perm6` when gapLen > 0, with:
   - all gap holes in one fBlock;
   - `(F^[gapLen c]) x = (head of face-successor chain).1` where x =
     first hole (or, if gapLen = 0, the successor head =
     `(touchedTPerm route …(chainLast c)…).1`);
   - `T (chainLast c)` relates the first hole: x = F (A (chainLast c)).1`.
   These feed `gapComplementRow` later: alpha of successor head =
   `alpha ((F^[gapLen c]) x)` and beta identity
   `gapComplementRow_beta_of_touchedT_predecessor`.

7. Counting. `chains_card`: number of ChainStarts = z.q (chainStartSet
   card — existing). `faces_eq_T_cycles`: chainFaceNext cycles biject with
   touchedTPerm cycles restricted-to… (each T-cycle contains ≥1 chain —
   existing `touchedTPerm_cycle_meets_chainStart`); enough: a surjection
   from chains to T-cycles constant on chainFaceNext-cycles and injective
   across them (cycle count equality `chainFaceNext_cycleCount =
   permCycleCount (touchedTPerm route)`   OR the ≤/≥ pair actually needed:
   #faces = c_U(T)).

Keep every statement route-parametric; no numeric family assumptions.
This file feeds both M0Bridge (m=0: no holes, gapLen ≡ 0, T = F) and the
general Coarsen.lean. No sorry. Build:
`PATH=$PWD/.elan/bin:$PATH lake build Superperm6.Chains`.
If an item is cleaner stated differently, adjust — consumers need: chain
lists with T-step structure, macroedge alpha/beta with the cost-3
compatibility across trails, trail count ≤ highCostCount+1, face
permutation with gap data, partition/counting facts.
