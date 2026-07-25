# Spec: Superperm6/CoarsenBridge.lean — the general positive-m bridge

Target theorems (consumed by Eliminations):

```
theorem coarsen_bridge {route hroute c} :
    RouteRealizesRegistryCandidate route hroute c →
    ∃ (inst : CoarsenedInstance (24 + c.family.m.val - c.r.val + c.family.a.val)
        (c.family.eta.val + 1 + c.family.b.val)
        (5 * c.family.m.val - c.r.val)
        (c.family.b.val)), True

theorem coarsen_bridge_forest {route hroute c} :
    RouteRealizesRegistryCandidate route hroute c →
    -- whichever instance the construction yields, when it carries no
    -- represented mark and no off-block hole it upgrades:
    (∃ inst : CoarsenedInstance k τ u b, marks inst = 0 ∧ exact charge) ∨' …
```

PACKAGING NOTE: the two-theorem shape above is a sketch. The precise
contract Eliminations needs is: for every realized candidate, EITHER
(i) a `CoarsenedInstance k τ u b` with at least one represented
omission run (Σ omissionRuns ≥ 1), OR (ii) a `CoarsenedInstance k τ (u−1) b`
(an off-block genuine hidden hole existed: total visible charge ≤ u−1;
supply it as an instance at budget u−1), OR (iii) a
`ForestInstance k τ u (c.r.val − c.family.a.val)` (no marks, no off-block:
exact charge, zero runs budget, payload).  When `c.family.b.val = 0` case
(iii) is forced.  State it as one disjunction theorem
`coarsen_bridge_cases` — this is what Eliminations consumes.  (Any
logically equivalent packaging is fine; keep the three budgets exact.)
k := 24 + m − r + a, τ := eta + 1 + b, u := 5m − r (all from c).

## Construction (follow Section57Closure/M0Bridge.lean as the pattern —
same skeleton, positive-m generalizations)

1. Chains/faces/trails: as in M0Bridge — `routeChainTrails` (singleton
   arcs) + `permCycleLists (chainFaceNext …)` faces + `surgery_final`.
   Merges = q − c_T where c_T = #faces (faces_eq_T_cycles).
2. Face deletion: keep one face per quotient component. Face ↦ component:
   the component of the block of (any chain's start); well-defined
   because A-steps stay inside a rotation class (Q-edge joins the blocks:
   `startBlocks_reachable_of_same_rClass`) and F-steps stay in the block;
   chains of one face all map to one component. Section per component:
   from `chainStartComponent_surjective` (Orbit.lean). Delete the other
   faces' final arcs via `trail_deletion` (Surgery.lean). Result: k arcs
   on ≤ p₀ + (q − c_T) + (c_T − k) = p₀ + q − k trails.
3. Trail budget: from `cheap_cover_profile_of_weight_at_most_865`:
   `highCostCount route = x.p − 1` so p₀ ≤ x.p, and loss ≤ 149 gives
   x.p ≤ 29 − x.r − x.q; identify x.r = z.r, x.q = z.q through the count
   equations (M0Bridge already does this identification — reuse the
   technique); then p₀ + q − k ≤ 29 − r − k = 5 − m − a = eta + 1 + b by
   z.k_eq and z.defect_four.  (Prove as a standalone arithmetic lemma.)
4. Rows: for each retained face-arc (rotation of the face with head
   chain u₀ and last chain v, `chainFaceNext v = u₀`): the MarkedRow
   `⟨gapComplementRow x (gapLen v), omitted⟩` where x = gapFirstHole v
   (or the faceNext head state when gapLen v = 0 — exactly as
   `gapComplementRow_start_eq_faceNext` packages it) and
   `omitted := positions i of the row interval whose state
   (F^[i]) row.start is NOT selected` (holes of the distinguished block
   inside the interval).
   - alpha/beta: `gapComplementRow_alpha_eq_chainAlpha` (head u₀) and
     `gapComplementRow_beta_eq_chainBeta` (last v) — trail chain
     condition (MarkedCompatible) then transports from ArcCompatible
     exactly as in M0Bridge.
   - `OmissionsInterior`: the states adjacent to the retained gap are
     selected: position 0 state = head-of-u₀'s start (a RunStart);
     last position state = `(A (chainLast v)).1`-ish — derive from
     `gap_F_iterate_eq_gapRunStart` / `chainGap_end_state`: the state
     after the interval's last position is the first hole of the
     retained gap, and the interval's LAST state is `F⁻¹` of it =
     `(F^[4]) x`; show it is selected: it is `A (chainLast v)`'s state?
     — in ChainTrails the gap source satisfies
     `gapFirstHole_eq_F_A : gapFirstHole v = F ((A …(chainLast v)…).1)`;
     hence the interval's last state IS `(A (chainLast v)).1` … prove
     `(F^[4]) (gapFirstHole v) = (runStartPerm route (chainLast v)).1`
     from F-order-5 (F^[5] = id: `insertionPerm6` order) + that identity.
     Selected ✓ (it is a run start). Position-0 state is the head chain's
     start ✓ selected. Interior omissions follow since a hole adjacent
     to a selected state on the F-line inside the interval can only sit
     strictly inside.
   - Row count = k, one per retained face ✓ from step 2.
5. Global disjointness (`MarkedDisjoint` pairwise over ALL retained
   rows): different retained faces are in different components;
   - blocks: the distinguished block contains a selected state of its
     component; distinct components ⇒ distinct blocks
     (`selected_blocks_ne_of_component_ne` after relating Row.block to
     startBlock).
   - visible masks: visible states are selected (definition of
     omitted!); their classes lie in their component; disjoint across
     components (`selected_rotation_classes_disjoint_of_component_ne`).
     Within-trail vs across-trail: state the instance's Pairwise over
     the flatten — all pairs are cross-component ✓.
6. Charges: `charge row = (5 − length) + #omitted` = number of holes of
   the distinguished block lying in (retained gap ∪ interval) = ALL
   holes of that block?? NO — only those in the retained gap (length
   deficit counts exactly gapLen v since length = 5 − gapLen v) plus
   holes inside the interval. Total over rows ≤ total holes u = 5m − r
   (`touchedHole_card`): injectivity — each counted hole is a hole of a
   DISTINCT block position: rows have distinct blocks ⇒ the counted
   (block, position) pairs are distinct holes ✓. Gives `charge_le`.
   Exactness/off-block bookkeeping for `coarsen_bridge_cases`:
   classify the b hidden gaps (gaps of chains OTHER than the k cut
   gaps): hidden gap g (of chain w, gapLen w ≥ 0):
   - gapLen w = 0: artificial — contributes nothing anywhere;
   - gapLen w > 0 and its hole-run's block IS some retained row's
     distinguished block: its holes lie inside that row's interval
     (they are block holes outside the retained gap — SHOW: the run
     cannot meet the retained gap's run: both are maximal F-contiguous
     hole runs, distinct gaps ⇒ disjoint, separated by selected states)
     ⇒ appears as ≥ 1 omitted position ⇒ Σ omissionRuns ≥ 1 → case (i);
   - gapLen w > 0, block not distinguished: its holes are counted by u
     but never by any row charge ⇒ Σ charges ≤ u − gapLen w ≤ u − 1 →
     case (ii) (build the SAME instance re-typed at budget u−1).
   If NO hidden gap has gapLen > 0: every hole belongs to a retained
   gap or a distinguished-block interval?? — careful: with all hidden
   gaps artificial, every hole lies in some RETAINED gap (each hole
   belongs to exactly one gap: the gap of the chain it precedes) ⇒
   Σ charges = u exactly and omitted = ∅ for every row ⇒ case (iii),
   including the payload (step 7).
   `runs_le : Σ omissionRuns ≤ b`: map each omission run injectively to
   a hidden gap (its maximal hole-run determines the chain it leads to);
   hidden gaps number q − k ≥ … wait: total gaps = q (one per chain);
   retained = k; hidden = q − k = b ✓ (z.q_eq). Prove the run ↦ gap map
   injective via (block, first-hole) determination.
7. Payload (case iii): `payloadBlocks := touchedBlocks \ (row blocks)`,
   card = M − k = r − a (z.M_eq, z.k_eq arithmetic). `payload_fresh` ✓
   definitional. `payload_cover`: a class C invisible in all rows: C
   meets the run-start set (`rotation_class_meets_runStartSet`); that
   start s is selected; if fBlock s.1 were a retained row's block, s
   would be a visible state of that row (rows contain ALL selected
   states of their block: interval = block ∖ retained-gap-holes and
   omitted = exactly the non-selected interval positions) ⇒ C visible,
   contradiction; so fBlock s.1 ∈ payloadBlocks and s.1 ∈ that block ∩ C ✓.

## Hygiene

New file(s): Superperm6/CoarsenBridge.lean (may add small adapter
lemmas to no existing file — create Superperm6/CoarsenAux.lean if
needed). Imports: Coarsen, Surgery, CycleLists, ChainTrails,
Section5Core, Structural, M0Bridge (reuse its private lemmas by copying
into CoarsenAux rather than editing M0Bridge). No sorry preferred; at
most TWO clearly-marked `-- WIP:` sorries if truly stuck, reported.
Build: `PATH=$PWD/.elan/bin:$PATH lake build Superperm6.CoarsenBridge`.
Lake lock: wait 60 s, retry. Commit new files + WORKLOG.md line.
