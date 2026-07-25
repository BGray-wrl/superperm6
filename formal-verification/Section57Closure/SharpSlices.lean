import Section57Closure.Capacity
import Mathlib.Data.List.Sort

/-!
# Sharp multi-trail forest slices

This file closes the equality cases which are not separated by the one-trail
capacity table alone.  The reflected search below enumerates an ordered list
of exact trail profiles.  The first row of the first trail is normalized to
the identity; later trails have arbitrary starts.  Block and visible-class
bitsets are shared across all trails, so the search enforces the global
disjointness in `ForestInstance`.

At a completed row system, the optional payload search branches only over one
representative of each of the 144 genuine insertion blocks.  It always chooses
a block meeting a currently missing rotation class, making the six-block
`m = 4` payload check small enough for native evaluation.
-/

namespace Superperm6.Section57Closure

open Superperm6
open SearchCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option profiler true

namespace SharpSearch

/-- Exact row-count/charge data for one nonempty trail. -/
structure TrailProfile where
  rows : Nat
  charge : Nat
  deriving DecidableEq, Repr

def profileRows : List TrailProfile → Nat
  | [] => 0
  | p :: ps => p.rows + profileRows ps

def profileCharge : List TrailProfile → Nat
  | [] => 0
  | p :: ps => p.charge + profileCharge ps

/-- The five ordinary (unmarked) row kinds. -/
def ordinaryKinds : List Kind :=
  [.full, .reset 2, .reset 3, .reset 4, .loop]

def ordinaryBucket (code : Nat) : List MirrorMarkedRow :=
  ordinaryKinds.flatMap fun k => kindBucket k code

def normalizedOrdinaryRows : List MirrorMarkedRow :=
  ordinaryKinds.flatMap startRows

def ordinaryRows : List MirrorMarkedRow :=
  (List.range 216).flatMap ordinaryBucket

def allFullMirrorRows : List MirrorMarkedRow :=
  allPermsList.map fun p => mkMirror p 4 0

/-- One full-row representative for each insertion block. -/
def blockRows : List MirrorMarkedRow :=
  (List.range 144).filterMap fun b =>
    allFullMirrorRows.find? fun r => r.block = b

def allClassBits : Nat := (1 <<< 120) - 1

def firstMissingClass (covered : Nat) : Option Nat :=
  (List.range 120).find? fun c => !covered.testBit c

/-- Can `extra` fresh genuine insertion blocks cover every missing class?
Once all classes are covered, any remaining slots can be filled by other
fresh blocks; in all applications there are at most seven slots and at most
28 row blocks already used. -/
def payloadPossible : Nat → Nat → Nat → Bool
  | 0, _usedBlocks, covered =>
      (covered &&& allClassBits) == allClassBits
  | extra + 1, usedBlocks, covered =>
      match firstMissingClass covered with
      | none => true
      | some c =>
          blockRows.any fun r =>
            (usedBlocks &&& blockBit r) == 0 &&
              r.visible.testBit c &&
              payloadPossible extra
                (usedBlocks ||| blockBit r) (covered ||| r.visible)

def rowFits (remainingRows remainingCharge : Nat)
    (r : MirrorMarkedRow) : Bool :=
  0 < remainingRows &&
    r.charge ≤ remainingCharge &&
    remainingCharge - r.charge ≤ 4 * (remainingRows - 1)

def rowFresh (usedBlocks usedClasses : Nat)
    (r : MirrorMarkedRow) : Bool :=
  (usedBlocks &&& blockBit r) == 0 &&
    (usedClasses &&& r.visible) == 0

/-- Shared recursion for the exact-profile forest counter.  `remainingRows`
and `remainingCharge` refer to the current trail; `profiles` are the later
trails.  Every recursive call consumes one row, hence the explicit fuel. -/
def forestCountAux (checkPayload : Bool) (extra : Nat) :
    Nat → List TrailProfile → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, profiles, remainingRows, remainingCharge, _curBeta,
      usedBlocks, usedClasses =>
      if profiles = [] && remainingRows = 0 && remainingCharge = 0 then
        if !checkPayload || payloadPossible extra usedBlocks usedClasses
        then 1 else 0
      else 0
  | fuel + 1, profiles, remainingRows, remainingCharge, curBeta,
      usedBlocks, usedClasses =>
      if remainingRows = 0 then
        if remainingCharge = 0 then
          match profiles with
          | [] =>
              if !checkPayload ||
                  payloadPossible extra usedBlocks usedClasses
              then 1 else 0
          | p :: ps =>
              if p.rows = 0 then 0
              else
                ordinaryRows.foldl (fun total r =>
                  if rowFits p.rows p.charge r &&
                      rowFresh usedBlocks usedClasses r then
                    total + forestCountAux checkPayload extra fuel ps
                      (p.rows - 1) (p.charge - r.charge) r.beta
                      (usedBlocks ||| blockBit r)
                      (usedClasses ||| r.visible)
                  else total) 0
        else 0
      else
        (ordinaryBucket curBeta).foldl (fun total r =>
          if rowFits remainingRows remainingCharge r &&
              rowFresh usedBlocks usedClasses r then
            total + forestCountAux checkPayload extra fuel profiles
              (remainingRows - 1) (remainingCharge - r.charge) r.beta
              (usedBlocks ||| blockBit r)
              (usedClasses ||| r.visible)
          else total) 0

/-- Count globally disjoint row systems with the given ordered profiles,
normalizing only the first row of the first trail. -/
def forestCount (profiles : List TrailProfile) (extra : Nat := 0)
    (checkPayload : Bool := false) : Nat :=
  match profiles with
  | [] =>
      if !checkPayload || payloadPossible extra 0 0 then 1 else 0
  | p :: ps =>
      if p.rows = 0 then 0
      else
        normalizedOrdinaryRows.foldl (fun total r =>
          if rowFits p.rows p.charge r then
            total + forestCountAux checkPayload extra
              (profileRows profiles - 1) ps
              (p.rows - 1) (p.charge - r.charge) r.beta
              (blockBit r) r.visible
          else total) 0

/-- All ordered lists of at most `trailSlots` nonempty profiles satisfying
the Appendix-B per-trail capacity bound and the requested total row/charge
counts. -/
def profileLists : Nat → Nat → Nat → List (List TrailProfile)
  | 0, _trailSlots, charge =>
      if charge = 0 then [[]] else []
  | _rows, 0, _charge => []
  | rows + 1, trailSlots + 1, charge =>
      (List.range (rows + 1)).flatMap fun before =>
        let n := before + 1
        (List.range (charge + 1)).flatMap fun v =>
          if n ≤ B v then
            (profileLists (rows + 1 - n) trailSlots (charge - v)).map
              fun ps => { rows := n, charge := v } :: ps
          else []

/-- Audited counts of normalized equality trails with `B(v)` rows and exact
charge `v`, for `0 ≤ v ≤ 15`.  These counts include ordinary loop rows. -/
def equalityTrailCounts : List Nat :=
  [1, 0, 1, 0, 1, 0, 0, 2, 2, 20, 28, 10, 4, 0, 2, 0]

def profileViable (p : TrailProfile) : Bool :=
  p.rows == B p.charge &&
    0 < equalityTrailCounts.getD p.charge 0

def viableProfileLists (k τ u : Nat) : List (List TrailProfile) :=
  (profileLists k τ u).filter fun ps => ps.all profileViable

/-- Exact ordinary histogram for a trail. -/
structure FineProfile where
  fulls : Nat
  resets : Nat
  weight : Nat
  loops : Nat
  deriving DecidableEq, Repr

def FineProfile.rows (p : FineProfile) : Nat :=
  p.fulls + p.resets + p.loops

def FineProfile.charge (p : FineProfile) : Nat :=
  p.weight + p.loops

def FineProfile.budget (p : FineProfile) : Budget :=
  { fullNeed := p.fulls, resets := p.resets,
    weight := p.weight, loops := p.loops }

def FineProfile.oneLoop (p : FineProfile) : FineProfile :=
  { p with loops := 1 }

/-- Every exact ordinary histogram compatible with a coarse profile.
The certified `c(X,H)` entry is an upper bound on the number of full rows,
so deficient trails are represented by ranging `fulls` from zero through
that bound. -/
def fineProfiles (p : TrailProfile) : List FineProfile :=
  Superperm6.cTable.flatMap fun q =>
    let X := q.1
    let H := q.2.1
    let c := q.2.2
    (List.range (c + 1)).filterMap fun f =>
      if H ≤ p.charge &&
          f + X + p.charge - H == p.rows then
        some (FineProfile.mk f X H (p.charge - H))
      else none

def expandProfileLists : List TrailProfile → List (List FineProfile)
  | [] => [[]]
  | p :: ps =>
      (fineProfiles p).flatMap fun q =>
        if q.rows = p.rows then
          (expandProfileLists ps).map fun qs => q :: qs
        else []

def fineProfileLists (k τ u : Nat) : List (List FineProfile) :=
  ((profileLists k τ u).filter fun ps =>
      ps.Pairwise fun p q => p.charge ≤ q.charge).flatMap expandProfileLists

def fineProfileRows : List FineProfile → Nat
  | [] => 0
  | p :: ps => p.rows + fineProfileRows ps

def arbitraryExactStartRows (b : Budget) : List MirrorMarkedRow :=
  ordinaryRows.filter fun r => (b.consumeExact (mirrorKind r)).isSome

/-- Exact-histogram version of the joint counter, with the proved P1/P2 phase
automaton enabled independently on every trail. -/
def fineForestCountAux (checkPayload : Bool) (extra : Nat) :
    Nat → List FineProfile → Budget → Nat → Nat → Nat → PhaseState → Nat
  | 0, profiles, current, _curBeta, usedBlocks, usedClasses, _phase =>
      if profiles = [] && current.done then
        if !checkPayload || payloadPossible extra usedBlocks usedClasses
        then 1 else 0
      else 0
  | fuel + 1, profiles, current, curBeta, usedBlocks, usedClasses, phase =>
      if current.done then
        match profiles with
        | [] =>
            if !checkPayload || payloadPossible extra usedBlocks usedClasses
            then 1 else 0
        | p :: ps =>
            (arbitraryExactStartRows p.budget).foldl (fun total r =>
              if decide (PhaseAllowed PhaseState.empty (mirrorKind r)) &&
                  rowFresh usedBlocks usedClasses r then
                match p.budget.consumeExact (mirrorKind r) with
                | some b' =>
                    total + fineForestCountAux checkPayload extra fuel ps b'
                      r.beta (usedBlocks ||| blockBit r)
                      (usedClasses ||| r.visible)
                      (PhaseState.empty.shift (mirrorKind r))
                | none => total
              else total) 0
      else
        (exactCandidateRows current curBeta).foldl (fun total r =>
          if decide (PhaseAllowed phase (mirrorKind r)) &&
              rowFresh usedBlocks usedClasses r then
            match current.consumeExact (mirrorKind r) with
            | some b' =>
                total + fineForestCountAux checkPayload extra fuel profiles b'
                  r.beta (usedBlocks ||| blockBit r)
                  (usedClasses ||| r.visible)
                  (phase.shift (mirrorKind r))
            | none => total
          else total) 0

def fineForestCount (profiles : List FineProfile) (extra : Nat := 0)
    (checkPayload : Bool := false) : Nat :=
  match profiles with
  | [] =>
      if !checkPayload || payloadPossible extra 0 0 then 1 else 0
  | p :: ps =>
      (exactStartCandidateRows p.budget).foldl (fun total r =>
        if decide (PhaseAllowed PhaseState.empty (mirrorKind r)) then
          match p.budget.consumeExact (mirrorKind r) with
          | some b' =>
              total + fineForestCountAux checkPayload extra
                (fineProfileRows profiles - 1) ps b' r.beta
                (blockBit r) r.visible
                (PhaseState.empty.shift (mirrorKind r))
          | none => total
        else total) 0

/-- Materialize all normalized trails for one exact histogram. -/
def normalizedFineTrailsAux :
    Nat → Nat → Budget → Nat → Nat → PhaseState →
      List (List MirrorMarkedRow)
  | 0, _curBeta, b, _usedBlocks, _usedClasses, _phase =>
      if b.done then [[]] else []
  | fuel + 1, curBeta, b, usedBlocks, usedClasses, phase =>
      if b.done then [[]]
      else
        (exactCandidateRows b curBeta).flatMap fun r =>
          if decide (PhaseAllowed phase (mirrorKind r)) &&
              rowFresh usedBlocks usedClasses r then
            match b.consumeExact (mirrorKind r) with
            | some b' =>
                (normalizedFineTrailsAux fuel r.beta b'
                  (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
                  (phase.shift (mirrorKind r))).map fun rs => r :: rs
            | none => []
          else []

def normalizedFineTrails (p : FineProfile) :
    List (List MirrorMarkedRow) :=
  (exactStartCandidateRows p.budget).flatMap fun r =>
    if decide (PhaseAllowed PhaseState.empty (mirrorKind r)) then
      match p.budget.consumeExact (mirrorKind r) with
      | some b' =>
          (normalizedFineTrailsAux (p.rows - 1) r.beta b'
            (blockBit r) r.visible
            (PhaseState.empty.shift (mirrorKind r))).map fun rs => r :: rs
      | none => []
    else []

structure PackedTrail where
  rows : List MirrorMarkedRow
  blocks : Nat
  classes : Nat
  deriving DecidableEq

def packTrail (rows : List MirrorMarkedRow) : PackedTrail :=
  { rows
    blocks := rows.foldl (fun bits r => bits ||| blockBit r) 0
    classes := rows.foldl (fun bits r => bits ||| r.visible) 0 }

def relabelMirror (σ : Perm6) (r : MirrorMarkedRow) : MirrorMarkedRow :=
  mkMirror (relabelPerm σ r.start) r.lengthCode r.omissions

def relabelPackedTrail (σ : Perm6) (t : PackedTrail) : PackedTrail :=
  packTrail (t.rows.map (relabelMirror σ))

def normalizedPackedTrails (p : FineProfile) : List PackedTrail :=
  (normalizedFineTrails p).map packTrail

def orientedPackedTrails (p : FineProfile) : List PackedTrail :=
  (normalizedPackedTrails p).flatMap fun t =>
    allPermsList.map fun σ => relabelPackedTrail σ t

def packedFresh (usedBlocks usedClasses : Nat) (t : PackedTrail) : Bool :=
  (usedBlocks &&& t.blocks) == 0 &&
    (usedClasses &&& t.classes) == 0

def packedJoinCountAux (checkPayload : Bool) (extra : Nat) :
    List (List PackedTrail) → Nat → Nat → Nat
  | [], usedBlocks, usedClasses =>
      if !checkPayload || payloadPossible extra usedBlocks usedClasses
      then 1 else 0
  | candidates :: rest, usedBlocks, usedClasses =>
      candidates.foldl (fun total t =>
        if packedFresh usedBlocks usedClasses t then
          total + packedJoinCountAux checkPayload extra rest
            (usedBlocks ||| t.blocks) (usedClasses ||| t.classes)
        else total) 0

/-- Cached-list form of the same joint search.  Each equality-trail list is
materialized once, then the global joins are just bit operations. -/
def packedForestCount (profiles : List FineProfile) (extra : Nat := 0)
    (checkPayload : Bool := false) : Nat :=
  match profiles with
  | [] =>
      if !checkPayload || payloadPossible extra 0 0 then 1 else 0
  | p :: ps =>
      let firsts := normalizedPackedTrails p
      let later := ps.map orientedPackedTrails
      firsts.foldl (fun total t =>
        total + packedJoinCountAux checkPayload extra later
          t.blocks t.classes) 0

/-- Cheap certified prefilter.  A real trail with this exact profile makes
the phase search succeed, so profiles rejected here can be removed before
the more expensive materializing joint search. -/
def phaseViableFineProfile (fuel : Nat) (p : FineProfile) : Bool :=
  phaseSearch fuel p.budget

/-- Short-circuiting emptiness mirror of `normalizedFineTrailsAux`. -/
def exactFineTrailExistsAux :
    Nat → Nat → Budget → Nat → Nat → PhaseState → Bool
  | 0, _curBeta, b, _usedBlocks, _usedClasses, _phase => b.done
  | fuel + 1, curBeta, b, usedBlocks, usedClasses, phase =>
      if b.done then true
      else
        (exactCandidateRows b curBeta).any fun r =>
          decide (PhaseAllowed phase (mirrorKind r)) &&
            rowFresh usedBlocks usedClasses r &&
            match b.consumeExact (mirrorKind r) with
            | some b' =>
                exactFineTrailExistsAux fuel r.beta b'
                  (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
                  (phase.shift (mirrorKind r))
            | none => false

/-- Short-circuiting exact normalized-trail existence search. -/
def exactFineTrailExists (p : FineProfile) : Bool :=
  (exactStartCandidateRows p.budget).any fun r =>
    decide (PhaseAllowed PhaseState.empty (mirrorKind r)) &&
      match p.budget.consumeExact (mirrorKind r) with
      | some b' =>
          exactFineTrailExistsAux (p.rows - 1) r.beta b'
            (blockBit r) r.visible
            (PhaseState.empty.shift (mirrorKind r))
      | none => false

def searchedFineProfileLists (k τ u : Nat) : List (List FineProfile) :=
  (fineProfileLists k τ u).filter fun ps =>
    ps.all fun p => (phaseFindExact k p.budget).isSome

def sharpBaseCount (k τ u : Nat) : Nat :=
  (searchedFineProfileLists k τ u).foldl
    (fun total ps => total + packedForestCount ps) 0

def sharpPayloadCount (k τ u extra : Nat) : Nat :=
  (searchedFineProfileLists k τ u).foldl
    (fun total ps => total + packedForestCount ps extra true) 0

end SharpSearch

/-! ## Model-side preparation -/

open SharpSearch

/-- Total charge on one trail. -/
def modelTrailCharge (rows : List MarkedRow) : Nat :=
  (rows.map MarkedRow.charge).sum

/-- The coarse profile read from an actual unmarked trail. -/
def modelTrailProfile (rows : List MarkedRow) : TrailProfile :=
  { rows := rows.length, charge := modelTrailCharge rows }

/-- The exact ordinary histogram read from an actual unmarked trail. -/
def modelFineProfile (rows : List MarkedRow) : FineProfile :=
  let t := modelTally rows
  { fulls := t.fulls
    resets := t.resets
    weight := t.weight
    loops := t.loops }

theorem markedDisjoint_symm {x y : MarkedRow} :
    MarkedDisjoint x y → MarkedDisjoint y x := by
  rintro ⟨hblock, hvisible⟩
  exact ⟨Ne.symm hblock, hvisible.symm⟩

/-- Every trail of a forest instance is a certified search-model trail. -/
theorem forestModelTrail {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) {rows : List MarkedRow}
    (hrows : rows ∈ inst.trails) : ModelTrail rows := by
  refine ⟨?_, inst.compat rows hrows, (List.pairwise_flatten.mp inst.disjoint).1
    rows hrows⟩
  intro x hx
  left
  apply inst.unmarked x
  exact List.mem_flatten.mpr ⟨rows, hrows, hx⟩

/-- Deleting empty trails does not change the flattened row system. -/
theorem flatten_filter_ne_nil :
    ∀ trails : List (List MarkedRow),
      (trails.filter fun t => t ≠ []).flatten = trails.flatten
  | [] => rfl
  | t :: ts => by
      by_cases ht : t = []
      · subst t
        change (ts.filter fun t => t ≠ []).flatten = ts.flatten
        exact flatten_filter_ne_nil ts
      · change
          ((t :: ts).filter fun t => t ≠ []).flatten =
            t ++ ts.flatten
        rw [List.filter_cons_of_pos (by simpa using ht)]
        simp only [List.flatten_cons]
        rw [flatten_filter_ne_nil ts]

/-- Canonical trail order used by the reflected joint search: empty trails
are removed and the remaining trails are sorted by charge. -/
def canonicalForestTrails {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) : List (List MarkedRow) :=
  (inst.trails.filter fun t => t ≠ []).insertionSort
    fun s t => modelTrailCharge s ≤ modelTrailCharge t

theorem canonicalForestTrails_perm {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) :
    (canonicalForestTrails inst).flatten.Perm inst.trails.flatten := by
  exact (List.perm_insertionSort
    (fun s t => modelTrailCharge s ≤ modelTrailCharge t)
    (inst.trails.filter fun t => t ≠ [])).flatten.trans
      (by rw [flatten_filter_ne_nil])

theorem canonicalForestTrails_length_le {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) :
    (canonicalForestTrails inst).length ≤ τ := by
  calc
    (canonicalForestTrails inst).length =
        (inst.trails.filter fun t => t ≠ []).length :=
      List.length_insertionSort _ _
    _ ≤ inst.trails.length := List.length_filter_le _ _
    _ ≤ τ := inst.trail_count

theorem canonicalForestTrails_ne_nil {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) {rows : List MarkedRow}
    (hrows : rows ∈ canonicalForestTrails inst) : rows ≠ [] := by
  have hm : rows ∈ inst.trails.filter fun t => t ≠ [] := by
    simpa [canonicalForestTrails] using hrows
  exact of_decide_eq_true (List.mem_filter.mp hm).2

theorem canonicalForestTrails_modelTrail {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) {rows : List MarkedRow}
    (hrows : rows ∈ canonicalForestTrails inst) : ModelTrail rows := by
  have hm : rows ∈ inst.trails.filter fun t => t ≠ [] := by
    simpa [canonicalForestTrails] using hrows
  exact forestModelTrail inst (List.mem_filter.mp hm).1

theorem canonicalForestTrails_pairwise {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) :
    (canonicalForestTrails inst).flatten.Pairwise MarkedDisjoint := by
  exact (canonicalForestTrails_perm inst).symm.pairwise inst.disjoint
    markedDisjoint_symm

theorem canonicalForestTrails_row_count {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) :
    (canonicalForestTrails inst).flatten.length = k := by
  rw [(canonicalForestTrails_perm inst).length_eq, inst.row_count]

theorem canonicalForestTrails_charge {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) :
    ((canonicalForestTrails inst).flatten.map MarkedRow.charge).sum = u := by
  have hp := (canonicalForestTrails_perm inst).map MarkedRow.charge
  rw [hp.sum_eq, inst.charge_eq]

theorem canonicalForestTrails_sorted {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) :
    (canonicalForestTrails inst).Pairwise
      (fun s t => modelTrailCharge s ≤ modelTrailCharge t) := by
  exact List.pairwise_insertionSort _ _

theorem modelTally_marked_counts_zero (rows : List MarkedRow)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅) :
    let t := modelTally rows
    t.single1 = 0 ∧ t.single2 = 0 ∧ t.single3 = 0 ∧ t.double = 0 := by
  induction rows with
  | nil => simp [modelTally]
  | cons x xs ih =>
      have hx := hunmarked x (by simp)
      have htail := ih (fun y hy => hunmarked y (by simp [hy]))
      by_cases hfull : x.row.lengthCode.val = 4
      · simp [modelTally, modelKind, hx, hfull, Tally.addKind, htail]
      · by_cases hloop : x.row.lengthCode.val = 3
        · simp [modelTally, modelKind, hx, hfull, hloop,
            Tally.addKind, htail]
        · simp [modelTally, modelKind, hx, hfull, hloop,
            Tally.addKind, htail]

/-- Keep all ordinary non-loop rows and one selected loop row. -/
def keepOneLoop (chosen : MarkedRow) (rows : List MarkedRow) :
    List MarkedRow :=
  rows.filter fun y => y = chosen ∨ modelKind y ≠ .loop

theorem keepOneLoop_cons_of_keep (chosen y : MarkedRow)
    (ys : List MarkedRow) (hkeep : y = chosen ∨ modelKind y ≠ .loop) :
    keepOneLoop chosen (y :: ys) =
      y :: keepOneLoop chosen ys := by
  simp [keepOneLoop, hkeep]

theorem keepOneLoop_cons_of_drop (chosen y : MarkedRow)
    (ys : List MarkedRow) (hdrop : y ≠ chosen)
    (hloop : modelKind y = .loop) :
    keepOneLoop chosen (y :: ys) =
      keepOneLoop chosen ys := by
  simp [keepOneLoop, hdrop, hloop]

theorem modelTrail_keepOneLoop (chosen : MarkedRow)
    (rows : List MarkedRow) (hmodel : ModelTrail rows) :
    ModelTrail (keepOneLoop chosen rows) := by
  refine ⟨?_, ?_, hmodel.2.2.filter _⟩
  · intro x hx
    exact hmodel.1 x (List.mem_of_mem_filter hx)
  · unfold keepOneLoop
    apply isChain_filter_of_bridge (hbridge := ?_) hmodel.2.1
    intro x y z hy hxy hyz
    have hyloop : modelKind y = .loop := by
      by_contra hne
      simp [hne] at hy
    have hrow := (modelKind_loop_row hyloop).2
    have hbeta : y.row.beta = alpha y.row.start := by
      rw [hrow]
      exact loop_beta_eq_alpha y.row.start
    unfold MarkedCompatible RowCompatible at *
    rw [hxy, ← hbeta]
    exact hyz

theorem modelTrail_nodup (rows : List MarkedRow)
    (hmodel : ModelTrail rows) : rows.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact hmodel.2.2.imp (by
    intro x y hxy hEq
    subst y
    exact hxy.1 rfl)

theorem keepOneLoop_eq_eraseLoops_of_not_mem (chosen : MarkedRow) :
    ∀ rows : List MarkedRow, chosen ∉ rows →
      keepOneLoop chosen rows = eraseLoops rows
  | [], _ => rfl
  | y :: ys, hnot => by
      have hy : y ≠ chosen := by
        intro h
        apply hnot
        simp [h]
      have htail : chosen ∉ ys := by
        intro h
        exact hnot (by simp [h])
      have ih := keepOneLoop_eq_eraseLoops_of_not_mem chosen ys htail
      by_cases hloop : modelKind y = .loop
      · rw [keepOneLoop_cons_of_drop chosen y ys hy hloop,
          eraseLoops_cons, ih]
        simp [hloop]
      · rw [keepOneLoop_cons_of_keep chosen y ys (Or.inr hloop),
          eraseLoops_cons, if_neg hloop, ih]

theorem addKind_loop_comm (t : Tally) (k : Kind) :
    (t.addKind .loop).addKind k =
      (t.addKind k).addKind .loop := by
  cases k with
  | single c =>
      by_cases h1 : c = 1
      · subst c
        simp [Tally.addKind, Nat.add_comm]
      by_cases h2 : c = 2
      · subst c
        simp [Tally.addKind, Nat.add_comm]
      by_cases h3 : c = 3
      · subst c
        simp [Tally.addKind, Nat.add_comm]
      simp [Tally.addKind, h1, h2, h3, Nat.add_comm]
  | _ => simp [Tally.addKind, Nat.add_comm]

theorem modelTally_keepOneLoop (chosen : MarkedRow)
    (hchosen : modelKind chosen = .loop) :
    ∀ rows : List MarkedRow, chosen ∈ rows → rows.Nodup →
      modelTally (keepOneLoop chosen rows) =
        (modelTally (eraseLoops rows)).addKind .loop
  | [], hmem, _ => by simp at hmem
  | y :: ys, hmem, hnodup => by
      rw [List.nodup_cons] at hnodup
      simp only [List.mem_cons] at hmem
      rcases hmem with hEq | htail
      · subst y
        have hrest :=
          keepOneLoop_eq_eraseLoops_of_not_mem chosen ys hnodup.1
        rw [keepOneLoop_cons_of_keep chosen chosen ys (Or.inl rfl),
          eraseLoops_cons, hchosen, hrest]
        simp [modelTally, hchosen]
      · have hy : y ≠ chosen := by
          intro hEq
          apply hnodup.1
          simpa [hEq] using htail
        have ih := modelTally_keepOneLoop chosen hchosen ys htail hnodup.2
        by_cases hyloop : modelKind y = .loop
        · rw [keepOneLoop_cons_of_drop chosen y ys hy hyloop,
            eraseLoops_cons, hyloop]
          exact ih
        · rw [keepOneLoop_cons_of_keep chosen y ys (Or.inr hyloop),
            eraseLoops_cons, if_neg hyloop]
          simp only [modelTally, ih]
          exact addKind_loop_comm _ _

theorem addKind_loops_of_ne_loop (t : Tally) (k : Kind)
    (hk : k ≠ .loop) : (t.addKind k).loops = t.loops := by
  cases k with
  | single c =>
      by_cases h1 : c = 1
      · subst c
        simp [Tally.addKind]
      by_cases h2 : c = 2
      · subst c
        simp [Tally.addKind]
      by_cases h3 : c = 3
      · subst c
        simp [Tally.addKind]
      simp [Tally.addKind, h1, h2, h3]
  | _ => simp_all [Tally.addKind]

theorem exists_modelKind_loop_of_loops_pos (rows : List MarkedRow)
    (hpos : 0 < (modelTally rows).loops) :
    ∃ x ∈ rows, modelKind x = .loop := by
  by_contra hnone
  push_neg at hnone
  have hzero : (modelTally rows).loops = 0 := by
    clear hpos
    induction rows with
    | nil => rfl
    | cons x xs ih =>
        simp only [modelTally]
        rw [addKind_loops_of_ne_loop _ _
          (hnone x (by simp))]
        exact ih (fun y hy => hnone y (by simp [hy]))
  omega

@[simp] theorem FineProfile.rows_modelFineProfile (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅) :
    (modelFineProfile rows).rows = rows.length := by
  have hlen := length_eq_tallyRows rows hmodel.1
  have ht := modelTally_marked_counts_zero rows hunmarked
  dsimp [modelFineProfile, FineProfile.rows]
  dsimp at ht
  simp [tallyRows, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2] at hlen
  omega

@[simp] theorem FineProfile.charge_modelFineProfile (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅) :
    (modelFineProfile rows).charge = modelTrailCharge rows := by
  have hcharge := charge_sum_eq_tally rows hmodel.1
  have ht := modelTally_marked_counts_zero rows hunmarked
  dsimp [modelFineProfile, FineProfile.charge, modelTrailCharge]
  dsimp at ht
  simp [tallyCharge, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2] at hcharge
  omega

theorem unmarked_trail_rows_le_B (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅)
    (hcharge : modelTrailCharge rows ≤ 20) :
    rows.length ≤ B (modelTrailCharge rows) := by
  let t := modelTally rows
  have hzero := modelTally_marked_counts_zero rows hunmarked
  have hchargeEq :=
    FineProfile.charge_modelFineProfile rows hmodel hunmarked
  refine trail_rows_le_B (rows := rows)
    (X := t.resets) (H := t.weight) (J := t.loops)
    (v := modelTrailCharge rows) hmodel ?_ ?_ hcharge
  · simpa [t] using hzero
  · simpa [modelFineProfile, FineProfile.charge, t] using hchargeEq

@[simp] theorem profileRows_modelTrailProfiles :
    ∀ trails : List (List MarkedRow),
      profileRows (trails.map modelTrailProfile) = trails.flatten.length
  | [] => rfl
  | rows :: trails => by
      simp [profileRows, modelTrailProfile,
        profileRows_modelTrailProfiles trails]

@[simp] theorem profileCharge_modelTrailProfiles :
    ∀ trails : List (List MarkedRow),
      profileCharge (trails.map modelTrailProfile) =
        (trails.flatten.map MarkedRow.charge).sum
  | [] => rfl
  | rows :: trails => by
      simp [profileCharge, modelTrailProfile, modelTrailCharge,
        profileCharge_modelTrailProfiles trails, List.sum_append]

theorem modelTrailProfiles_mem_profileLists :
    ∀ (trails : List (List MarkedRow)) (k τ u : Nat),
      (∀ rows ∈ trails, rows ≠ []) →
      trails.length ≤ τ →
      trails.flatten.length = k →
      (trails.flatten.map MarkedRow.charge).sum = u →
      (∀ rows ∈ trails,
        rows.length ≤ B (modelTrailCharge rows)) →
      trails.map modelTrailProfile ∈ profileLists k τ u
  | [], k, τ, u, _hne, _hτ, hk, hu, _hcap => by
      simp at hk hu
      subst k
      subst u
      simp [profileLists]
  | rows :: trails, k, τ, u, hne, hτ, hk, hu, hcap => by
      have hrowsPos : 0 < rows.length :=
        Nat.pos_of_ne_zero (by
          simpa using hne rows (by simp))
      have hτPos : 0 < τ := by
        simp only [List.length_cons] at hτ
        omega
      obtain ⟨τ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : τ ≠ 0)
      have hk' : k = rows.length + trails.flatten.length := by
        simpa using hk.symm
      have hu' :
          u = modelTrailCharge rows +
            (trails.flatten.map MarkedRow.charge).sum := by
        simpa [modelTrailCharge, List.sum_append] using hu.symm
      subst k
      subst u
      obtain ⟨before, hbefore⟩ := Nat.exists_eq_succ_of_ne_zero
        (by omega : rows.length ≠ 0)
      have htail :=
        modelTrailProfiles_mem_profileLists trails trails.flatten.length τ'
          (trails.flatten.map MarkedRow.charge).sum
          (fun t ht => hne t (by simp [ht]))
          (by simpa using hτ)
          rfl rfl
          (fun t ht => hcap t (by simp [ht]))
      simp only [List.map_cons, List.flatten_cons, List.length_append,
        List.map_append, List.sum_append, modelTrailCharge] at hu' ⊢
      rw [hbefore]
      rw [show before.succ + trails.flatten.length =
        (before + trails.flatten.length) + 1 by omega]
      simp only [profileLists, List.mem_flatMap, List.mem_range,
        List.mem_map]
      refine ⟨before, by omega, ?_⟩
      refine ⟨(rows.map MarkedRow.charge).sum, by omega, ?_⟩
      have hrowsCap := hcap rows (by simp)
      have hrowsCap' :
          before + 1 ≤ B (rows.map MarkedRow.charge).sum := by
        simpa [modelTrailCharge, hbefore] using hrowsCap
      simp only [hrowsCap', ↓reduceIte, List.mem_map]
      rw [show before + trails.flatten.length + 1 - (before + 1) =
          trails.flatten.length by omega]
      rw [show (rows.map MarkedRow.charge).sum +
            (trails.flatten.map MarkedRow.charge).sum -
            (rows.map MarkedRow.charge).sum =
          (trails.flatten.map MarkedRow.charge).sum by omega]
      refine ⟨trails.map modelTrailProfile, htail, ?_⟩
      simp [modelTrailProfile, modelTrailCharge, hbefore]

theorem canonicalForest_unmarked {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) {x : MarkedRow}
    (hx : x ∈ (canonicalForestTrails inst).flatten) :
    x.omitted = ∅ := by
  apply inst.unmarked x
  exact (canonicalForestTrails_perm inst).mem_iff.mp hx

theorem canonicalForestProfiles_mem {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) (hu : u ≤ 20) :
    (canonicalForestTrails inst).map modelTrailProfile ∈
      profileLists k τ u := by
  apply modelTrailProfiles_mem_profileLists
  · exact fun rows hrows => canonicalForestTrails_ne_nil inst hrows
  · exact canonicalForestTrails_length_le inst
  · exact canonicalForestTrails_row_count inst
  · exact canonicalForestTrails_charge inst
  · intro rows hrows
    have hmodel := canonicalForestTrails_modelTrail inst hrows
    have hunmarked : ∀ x ∈ rows, x.omitted = ∅ := by
      intro x hx
      apply canonicalForest_unmarked inst
      exact List.mem_flatten.mpr ⟨rows, hrows, hx⟩
    apply unmarked_trail_rows_le_B rows hmodel hunmarked
    have hle :
        modelTrailCharge rows ≤
          ((canonicalForestTrails inst).flatten.map
            MarkedRow.charge).sum := by
      rw [List.map_flatten, List.sum_flatten]
      apply List.single_le_sum
      · exact fun _ _ => Nat.zero_le _
      · apply List.mem_map.mpr
        refine ⟨rows.map MarkedRow.charge, ?_, by
          simp [modelTrailCharge]⟩
        exact List.mem_map.mpr ⟨rows, hrows, rfl⟩
    rw [canonicalForestTrails_charge inst] at hle
    exact hle.trans hu

theorem modelFineProfile_mem_fineProfiles (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅)
    (hcharge : modelTrailCharge rows ≤ 20) :
    modelFineProfile rows ∈ fineProfiles (modelTrailProfile rows) := by
  let t := modelTally rows
  have hzero := modelTally_marked_counts_zero rows hunmarked
  have hbounds := modelTally_reset_weight_bounds rows hmodel.1
  have hchargeEq :=
    FineProfile.charge_modelFineProfile rows hmodel hunmarked
  have hcharge' :
      modelTrailCharge rows = t.weight + t.loops := by
    simpa [modelFineProfile, FineProfile.charge, t] using hchargeEq.symm
  have hHv : t.weight ≤ modelTrailCharge rows := by
    omega
  obtain ⟨c, hc⟩ := cTable_covers_feasible
    (X := t.resets) (H := t.weight)
    (by omega) hbounds.1 hbounds.2
  let core := eraseLoops rows
  have hcore := modelTrail_eraseLoops rows hmodel
  have htally := modelTally_eraseLoops rows hmodel.1
  have hordinary : OrdinaryProfile core t.resets t.weight := by
    simp [OrdinaryProfile, core, htally, t, hzero]
  have hfull := (cTable_entry hc).1 core hcore hordinary
  have hfullEq : (modelTally core).fulls = t.fulls := by
    simpa [core, t] using congrArg Tally.fulls htally
  have hlen := length_eq_tallyRows rows hmodel.1
  have hlen' :
      rows.length = t.fulls + t.resets + t.loops := by
    simpa [tallyRows, t, hzero] using hlen
  have hfullLe : t.fulls ≤ c := by omega
  unfold fineProfiles
  apply List.mem_flatMap.mpr
  refine ⟨(t.resets, t.weight, c), hc, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨t.fulls, by simp; omega, ?_⟩
  have hsub :
      modelTrailCharge rows - t.weight = t.loops := by omega
  have hcondition :
      t.fulls + t.resets + modelTrailCharge rows - t.weight =
        rows.length := by omega
  simp [modelTrailProfile, hHv, hcondition, modelFineProfile, t, hsub]

theorem modelFineProfiles_mem_expand :
    ∀ trails : List (List MarkedRow),
      (∀ rows ∈ trails, ModelTrail rows) →
      (∀ rows ∈ trails, ∀ x ∈ rows, x.omitted = ∅) →
      (∀ rows ∈ trails, modelTrailCharge rows ≤ 20) →
      trails.map modelFineProfile ∈
        expandProfileLists (trails.map modelTrailProfile)
  | [], _hmodel, _hunmarked, _hcharge => by
      simp [expandProfileLists]
  | rows :: trails, hmodel, hunmarked, hcharge => by
      have hrModel := hmodel rows (by simp)
      have hrUnmarked : ∀ x ∈ rows, x.omitted = ∅ :=
        fun x hx => hunmarked rows (by simp) x hx
      have hrFine := modelFineProfile_mem_fineProfiles rows hrModel hrUnmarked
        (hcharge rows (by simp))
      have hrRows :=
        FineProfile.rows_modelFineProfile rows hrModel hrUnmarked
      have htail := modelFineProfiles_mem_expand trails
        (fun t ht => hmodel t (by simp [ht]))
        (fun t ht x hx => hunmarked t (by simp [ht]) x hx)
        (fun t ht => hcharge t (by simp [ht]))
      simp only [List.map_cons, expandProfileLists, List.mem_flatMap]
      refine ⟨modelFineProfile rows, hrFine, ?_⟩
      have hprofileRows :
          (modelFineProfile rows).rows =
            (modelTrailProfile rows).rows := by
        simpa [modelTrailProfile] using hrRows
      simp only [hprofileRows, ↓reduceIte, List.mem_map]
      exact ⟨trails.map modelFineProfile, htail, rfl⟩

theorem canonicalForestFineProfiles_mem {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) (hu : u ≤ 20) :
    (canonicalForestTrails inst).map modelFineProfile ∈
      fineProfileLists k τ u := by
  let trails := canonicalForestTrails inst
  let profiles := trails.map modelTrailProfile
  have hprofiles : profiles ∈ profileLists k τ u := by
    simpa [profiles, trails] using canonicalForestProfiles_mem inst hu
  have hsorted :
      profiles.Pairwise fun p q => p.charge ≤ q.charge := by
    apply List.pairwise_map.mpr
    exact (canonicalForestTrails_sorted inst).imp (by
      intro s t hst
      simpa [modelTrailProfile] using hst)
  have hmodel :
      ∀ rows ∈ trails, ModelTrail rows := by
    intro rows hrows
    exact canonicalForestTrails_modelTrail inst (by
      simpa [trails] using hrows)
  have hunmarked :
      ∀ rows ∈ trails, ∀ x ∈ rows, x.omitted = ∅ := by
    intro rows hrows x hx
    apply canonicalForest_unmarked inst
    exact List.mem_flatten.mpr
      ⟨rows, by simpa [trails] using hrows, hx⟩
  have hcharge :
      ∀ rows ∈ trails, modelTrailCharge rows ≤ 20 := by
    intro rows hrows
    have hle :
        modelTrailCharge rows ≤
          (trails.flatten.map MarkedRow.charge).sum := by
      rw [List.map_flatten, List.sum_flatten]
      apply List.single_le_sum
      · exact fun _ _ => Nat.zero_le _
      · apply List.mem_map.mpr
        refine ⟨rows.map MarkedRow.charge, ?_, by
          simp [modelTrailCharge]⟩
        exact List.mem_map.mpr ⟨rows, hrows, rfl⟩
    have htotal :
        (trails.flatten.map MarkedRow.charge).sum = u := by
      simpa [trails] using canonicalForestTrails_charge inst
    rw [htotal] at hle
    exact hle.trans hu
  have hexpand :
      trails.map modelFineProfile ∈ expandProfileLists profiles := by
    simpa [profiles] using modelFineProfiles_mem_expand trails
      hmodel hunmarked hcharge
  unfold fineProfileLists
  apply List.mem_flatMap.mpr
  refine ⟨profiles, ?_, hexpand⟩
  exact List.mem_filter.mpr ⟨hprofiles, by
    exact decide_eq_true hsorted⟩

/-! ## Completeness of the exact equality-trail materializer -/

def ExactMatches (b : Budget) (xs : List MirrorMarkedRow) : Prop :=
  let t := mirrorTally xs
  b.fullNeed = t.fulls ∧
    b.resets = t.resets ∧ b.weight = t.weight ∧ b.loops = t.loops ∧
    b.single1 = t.single1 ∧ b.single2 = t.single2 ∧
    b.single3 = t.single3 ∧ b.double = t.double

theorem exactMatches_to_matches {b : Budget} {xs : List MirrorMarkedRow}
    (h : ExactMatches b xs) : Matches b xs := by
  unfold ExactMatches Matches at *
  omega

theorem firstSome_isSome_of_mem {α β : Type*} (f : α → Option β)
    {xs : List α} {x : α} (hx : x ∈ xs)
    (hfx : (f x).isSome = true) :
    (firstSome xs f).isSome = true := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      by_cases hy : y = x
      · subst y
        cases h : f x <;> simp_all [firstSome]
      · have htail : x ∈ ys := hx.resolve_left (Ne.symm hy)
        cases h : f y with
        | none =>
            simp only [firstSome, h]
            exact ih htail
        | some z => simp [firstSome, h]

theorem exactMatches_nil_done {b : Budget} (h : ExactMatches b []) :
    b.done = true := by
  rcases b with ⟨f, r, w, l, s1, s2, s3, d⟩
  simp [ExactMatches, mirrorTally] at h
  simp [Budget.done, h]

theorem consumeExact_of_exactMatches_cons {b : Budget}
    {r : MirrorMarkedRow} {rs : List MirrorMarkedRow}
    (hsupported : Supported (mirrorKind r))
    (hmatch : ExactMatches b (r :: rs)) :
    ∃ b', b.consumeExact (mirrorKind r) = some b' ∧
      ExactMatches b' rs := by
  rcases b with ⟨f, nr, w, nl, s1, s2, s3, d⟩
  cases hk : mirrorKind r with
  | full =>
      refine ⟨⟨f - 1, nr, w, nl, s1, s2, s3, d⟩, ?_, ?_⟩
      · simp [Budget.consumeExact, hk, ExactMatches, mirrorTally,
          Tally.addKind] at hmatch ⊢
        omega
      · simp [ExactMatches, mirrorTally, hk, Tally.addKind] at hmatch ⊢
        omega
  | reset weight =>
      have hw : weight = 2 ∨ weight = 3 ∨ weight = 4 := by
        simpa [Supported, hk] using hsupported
      rcases hw with rfl | rfl | rfl <;>
        simp [ExactMatches, mirrorTally, hk, Tally.addKind,
          Budget.consumeExact, Budget.consume] at hmatch ⊢ <;> omega
  | loop =>
      simp [ExactMatches, mirrorTally, hk, Tally.addKind,
        Budget.consumeExact, Budget.consume] at hmatch ⊢
      omega
  | single charge =>
      have hc : charge = 1 ∨ charge = 2 ∨ charge = 3 := by
        simpa [Supported, hk] using hsupported
      rcases hc with rfl | rfl | rfl <;>
        simp [ExactMatches, mirrorTally, hk, Tally.addKind,
          Budget.consumeExact, Budget.consume] at hmatch ⊢ <;> omega
  | double =>
      simp [ExactMatches, mirrorTally, hk, Tally.addKind,
        Budget.consumeExact, Budget.consume] at hmatch ⊢
      omega
  | invalid =>
      simp [Supported, hk] at hsupported

theorem consumeExact_ne_none_of_cons {b : Budget}
    {r : MirrorMarkedRow} {rs : List MirrorMarkedRow}
    (hsupported : Supported (mirrorKind r))
    (hmatch : ExactMatches b (r :: rs)) :
    b.done = false := by
  by_contra hfalse
  have hdone : b.done = true := by
    cases h : b.done <;> simp_all
  rcases b with ⟨f, nr, w, nl, s1, s2, s3, d⟩
  simp [Budget.done] at hdone
  cases hk : mirrorKind r with
  | full =>
      simp [ExactMatches, mirrorTally, hk, Tally.addKind] at hmatch
      omega
  | reset weight =>
      simp [ExactMatches, mirrorTally, hk, Tally.addKind] at hmatch
      omega
  | loop =>
      simp [ExactMatches, mirrorTally, hk, Tally.addKind] at hmatch
      omega
  | single charge =>
      have hc : charge = 1 ∨ charge = 2 ∨ charge = 3 := by
        simpa [Supported, hk] using hsupported
      rcases hc with rfl | rfl | rfl <;>
        simp [ExactMatches, mirrorTally, hk, Tally.addKind] at hmatch <;>
        omega
  | double =>
      simp [ExactMatches, mirrorTally, hk, Tally.addKind] at hmatch
      omega
  | invalid =>
      simp [Supported, hk] at hsupported

theorem mem_exactCandidateRows_of_consume {b b' : Budget} {code : Nat}
    {r : MirrorMarkedRow}
    (hbucket : r ∈ kindBucket (mirrorKind r) code)
    (hsupported : Supported (mirrorKind r))
    (hconsume : b.consumeExact (mirrorKind r) = some b') :
    r ∈ exactCandidateRows b code := by
  unfold exactCandidateRows
  apply List.mem_flatMap.mpr
  refine ⟨mirrorKind r, supported_mem_availableKinds hsupported, ?_⟩
  simp [hconsume, hbucket]

theorem mem_exactStartCandidateRows_of_consume {b b' : Budget}
    {r : MirrorMarkedRow}
    (hstart : r ∈ startRows (mirrorKind r))
    (hsupported : Supported (mirrorKind r))
    (hconsume : b.consumeExact (mirrorKind r) = some b') :
    r ∈ exactStartCandidateRows b := by
  unfold exactStartCandidateRows
  apply List.mem_flatMap.mpr
  refine ⟨mirrorKind r, supported_mem_availableKinds hsupported, ?_⟩
  simp [hconsume, hstart]

theorem normalizedFineTrailsAux_complete :
    ∀ (xs : List MirrorMarkedRow) (fuel curBeta : Nat) (b : Budget)
      (usedBlocks usedClasses : Nat) (phase : PhaseState),
      BucketChain curBeta xs →
      Fresh usedBlocks usedClasses xs →
      AllSupported xs →
      ExactMatches b xs →
      NoBadFrom phase (xs.map mirrorKind) →
      xs.length ≤ fuel →
      xs ∈ normalizedFineTrailsAux fuel curBeta b
        usedBlocks usedClasses phase
  | [], fuel, curBeta, b, usedBlocks, usedClasses, phase,
      _hchain, _hfresh, _hsupported, hmatch, _hphase, _hlen => by
      have hdone := exactMatches_nil_done hmatch
      cases fuel <;> simp [normalizedFineTrailsAux, hdone]
  | r :: rs, fuel, curBeta, b, usedBlocks, usedClasses, phase,
      hchain, hfresh, hsupported, hmatch, hphase, hlen => by
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hdone := consumeExact_ne_none_of_cons
            (hsupported r (by simp)) hmatch
          rcases hchain with ⟨hbucket, hchainTail⟩
          rcases hfresh with ⟨hblock, hvisible, hfreshTail⟩
          rcases hphase with ⟨hphaseHead, hphaseTail⟩
          have hrSupported := hsupported r (by simp)
          rcases consumeExact_of_exactMatches_cons hrSupported hmatch with
            ⟨b', hconsume, hmatchTail⟩
          have hcand := mem_exactCandidateRows_of_consume
            hbucket hrSupported hconsume
          have htail := normalizedFineTrailsAux_complete rs fuel r.beta b'
            (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
            (phase.shift (mirrorKind r))
            hchainTail hfreshTail
            (fun s hs => hsupported s (by simp [hs]))
            hmatchTail hphaseTail (by simpa using hlen)
          simp only [normalizedFineTrailsAux, hdone, Bool.false_eq_true,
            ↓reduceIte, List.mem_flatMap]
          refine ⟨r, hcand, ?_⟩
          simp [rowFresh, hphaseHead, hblock, hvisible, hconsume, htail]

theorem exactFineTrailExistsAux_complete :
    ∀ (xs : List MirrorMarkedRow) (fuel curBeta : Nat) (b : Budget)
      (usedBlocks usedClasses : Nat) (phase : PhaseState),
      BucketChain curBeta xs →
      Fresh usedBlocks usedClasses xs →
      AllSupported xs →
      ExactMatches b xs →
      NoBadFrom phase (xs.map mirrorKind) →
      xs.length ≤ fuel →
      exactFineTrailExistsAux fuel curBeta b
        usedBlocks usedClasses phase = true
  | [], fuel, curBeta, b, usedBlocks, usedClasses, phase,
      _hchain, _hfresh, _hsupported, hmatch, _hphase, _hlen => by
      have hdone := exactMatches_nil_done hmatch
      cases fuel <;> simp [exactFineTrailExistsAux, hdone]
  | r :: rs, fuel, curBeta, b, usedBlocks, usedClasses, phase,
      hchain, hfresh, hsupported, hmatch, hphase, hlen => by
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hdone := consumeExact_ne_none_of_cons
            (hsupported r (by simp)) hmatch
          rcases hchain with ⟨hbucket, hchainTail⟩
          rcases hfresh with ⟨hblock, hvisible, hfreshTail⟩
          rcases hphase with ⟨hphaseHead, hphaseTail⟩
          have hrSupported := hsupported r (by simp)
          rcases consumeExact_of_exactMatches_cons hrSupported hmatch with
            ⟨b', hconsume, hmatchTail⟩
          have hcand := mem_exactCandidateRows_of_consume
            hbucket hrSupported hconsume
          have htail := exactFineTrailExistsAux_complete rs fuel r.beta b'
            (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
            (phase.shift (mirrorKind r))
            hchainTail hfreshTail
            (fun s hs => hsupported s (by simp [hs]))
            hmatchTail hphaseTail (by simpa using hlen)
          simp only [exactFineTrailExistsAux, hdone, Bool.false_eq_true,
            ↓reduceIte, List.any_eq_true]
          refine ⟨r, hcand, ?_⟩
          simp [rowFresh, hphaseHead, hblock, hvisible, hconsume, htail]

theorem phaseFindExactAux_complete
    (xs : List MirrorMarkedRow) (fuel curBeta : Nat) (b : Budget)
    (usedBlocks usedClasses usedVisible : Nat) (phase : PhaseState)
    (hchain : BucketChain curBeta xs)
    (hfresh : Fresh usedBlocks usedClasses xs)
    (hsupported : AllSupported xs)
    (hmatch : ExactMatches b xs)
    (hphase : NoBadFrom phase (xs.map mirrorKind))
    (hlen : xs.length ≤ fuel)
    (hcapacity : usedVisible + mirrorVisibleSum xs ≤ 120) :
    (phaseFindExactAux buckets fuel curBeta b usedBlocks usedClasses
      usedVisible phase).isSome = true := by
  induction xs generalizing fuel curBeta b usedBlocks usedClasses
      usedVisible phase with
  | nil =>
      have hdone := exactMatches_nil_done hmatch
      cases fuel <;> simp [phaseFindExactAux, hdone]
  | cons r rs ih =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hdone := consumeExact_ne_none_of_cons
            (hsupported r (by simp)) hmatch
          have hm : Matches b (r :: rs) :=
            exactMatches_to_matches hmatch
          have hrequired :
              usedVisible + b.requiredVisible ≤ 120 := by
            have hle := requiredVisible_le_of_matches hsupported hm
            omega
          rcases hchain with ⟨hbucket, hchainTail⟩
          rcases hfresh with ⟨hblock, hvisible, hfreshTail⟩
          have hrSupported : Supported (mirrorKind r) :=
            hsupported r (by simp)
          rcases consumeExact_of_exactMatches_cons hrSupported hmatch with
            ⟨b', hconsume, hmatchTail⟩
          have hcand : r ∈ exactCandidateRows b curBeta :=
            mem_exactCandidateRows_of_consume
              hbucket hrSupported hconsume
          have hcandWith :
              r ∈ exactCandidateRowsWith buckets b curBeta := by
            simpa [exactCandidateRows, exactCandidateRowsWith,
              kindBucket] using hcand
          have hcapacityTail :
              usedVisible + kindVisible (mirrorKind r) +
                  mirrorVisibleSum rs ≤ 120 := by
            simpa [mirrorVisibleSum, Nat.add_assoc] using hcapacity
          have hphaseHead : PhaseAllowed phase (mirrorKind r) :=
            hphase.1
          have hphaseRequired :
              b.fullNeed ≤ b.phaseFullCapacity phase :=
            requiredFull_le_phase hsupported hm hphase
          have hreset :
              2 * b.resets ≤ b.weight ∧ b.weight ≤ 4 * b.resets :=
            reset_weight_feasible_of_matches hsupported hm
          have hrec :
              (phaseFindExactAux buckets fuel r.beta b'
                (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
                (usedVisible + kindVisible (mirrorKind r))
                (phase.shift (mirrorKind r))).isSome = true :=
            ih fuel r.beta b' (usedBlocks ||| blockBit r)
              (usedClasses ||| r.visible)
              (usedVisible + kindVisible (mirrorKind r))
              (phase.shift (mirrorKind r))
              hchainTail hfreshTail
              (fun s hs => hsupported s (by simp [hs]))
              hmatchTail hphase.2 (by simpa using hlen) hcapacityTail
          cases hopt : phaseFindExactAux buckets fuel r.beta b'
              (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
              (usedVisible + kindVisible (mirrorKind r))
              (phase.shift (mirrorKind r)) with
          | none => simp [hopt] at hrec
          | some tail =>
              simp only [phaseFindExactAux, hdone, Bool.false_eq_true,
                ↓reduceIte]
              simp only [decide_eq_true_eq, hrequired, hreset,
                hphaseRequired, and_self, ↓reduceIte]
              apply firstSome_isSome_of_mem _ hcandWith
              simp [hphaseHead, hblock, hvisible, hconsume, hopt]

theorem exactMatches_modelFineProfile (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅) :
    ExactMatches (modelFineProfile rows).budget (rows.map encode) := by
  have htally := mirrorTally_map_encode rows hmodel.1
  have hzero := modelTally_marked_counts_zero rows hunmarked
  simp [ExactMatches, FineProfile.budget, modelFineProfile, htally, hzero]

theorem normalizedFineTrails_complete (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅)
    (hne : rows ≠ [])
    (hfirst : ∀ x xs, rows = x :: xs → x.row.start = 1) :
    rows.map encode ∈ normalizedFineTrails (modelFineProfile rows) := by
  cases rows with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
      let p := modelFineProfile (x :: xs)
      have hxAdm := hmodel.1 x (by simp)
      have hmatch : ExactMatches p.budget ((x :: xs).map encode) := by
        simpa [p] using exactMatches_modelFineProfile (x :: xs)
          hmodel hunmarked
      have hsupported : AllSupported ((x :: xs).map encode) :=
        supported_map_encode (x :: xs) hmodel.1
      have hrSupported : Supported (mirrorKind (encode x)) :=
        hsupported (encode x) (by simp)
      rcases consumeExact_of_exactMatches_cons hrSupported hmatch with
        ⟨b', hconsume, hmatchTail⟩
      have hstart : encode x ∈ startRows (mirrorKind (encode x)) := by
        rw [mirrorKind_encode x hxAdm]
        apply encode_mem_startRows x hxAdm
        exact hfirst x xs rfl
      have hcand := mem_exactStartCandidateRows_of_consume
        hstart hrSupported hconsume
      have hchain : BucketChain (encode x).beta (xs.map encode) :=
        bucketChain_map_encode x xs
          (fun y hy => hmodel.1 y (by simp [hy])) hmodel.2.1
      have hpair :
          ((x :: xs).map encode).Pairwise mirrorDisjoint := by
        apply List.pairwise_map.mpr
        exact hmodel.2.2.imp (by
          intro a b hab
          exact (mirrorDisjoint_encode_iff a b).mpr hab)
      have hfresh := fresh_zero_of_pairwise _ hpair
      rcases hfresh with ⟨_hblock, _hvisible, hfreshTail⟩
      have hphaseModel := modelTrail_noBadFrom (x :: xs) hmodel
      have hphase := noBadFrom_map_encode PhaseState.empty
        (x :: xs) hmodel.1 hphaseModel
      rcases hphase with ⟨hphaseHead, hphaseTail⟩
      have hpRows :
          p.rows = (x :: xs).length := by
        simpa [p] using FineProfile.rows_modelFineProfile
          (x :: xs) hmodel hunmarked
      have htail := normalizedFineTrailsAux_complete (xs.map encode)
        (p.rows - 1) (encode x).beta b'
        (blockBit (encode x)) (encode x).visible
        (PhaseState.empty.shift (mirrorKind (encode x)))
        hchain (by simpa using hfreshTail)
        (fun r hr => hsupported r (by simp [hr]))
        hmatchTail hphaseTail (by
          simp only [List.length_map]
          rw [hpRows]
          simp)
      change (encode x :: xs.map encode) ∈ normalizedFineTrails p
      simp only [normalizedFineTrails, List.mem_flatMap]
      refine ⟨encode x, hcand, ?_⟩
      simp [hphaseHead, hconsume, htail]

theorem exactFineTrailExists_complete (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅)
    (hne : rows ≠ [])
    (hfirst : ∀ x xs, rows = x :: xs → x.row.start = 1) :
    exactFineTrailExists (modelFineProfile rows) = true := by
  cases rows with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
      let p := modelFineProfile (x :: xs)
      have hxAdm := hmodel.1 x (by simp)
      have hmatch : ExactMatches p.budget ((x :: xs).map encode) := by
        simpa [p] using exactMatches_modelFineProfile (x :: xs)
          hmodel hunmarked
      have hsupported : AllSupported ((x :: xs).map encode) :=
        supported_map_encode (x :: xs) hmodel.1
      have hrSupported : Supported (mirrorKind (encode x)) :=
        hsupported (encode x) (by simp)
      rcases consumeExact_of_exactMatches_cons hrSupported hmatch with
        ⟨b', hconsume, hmatchTail⟩
      have hstart : encode x ∈ startRows (mirrorKind (encode x)) := by
        rw [mirrorKind_encode x hxAdm]
        apply encode_mem_startRows x hxAdm
        exact hfirst x xs rfl
      have hcand := mem_exactStartCandidateRows_of_consume
        hstart hrSupported hconsume
      have hchain : BucketChain (encode x).beta (xs.map encode) :=
        bucketChain_map_encode x xs
          (fun y hy => hmodel.1 y (by simp [hy])) hmodel.2.1
      have hpair :
          ((x :: xs).map encode).Pairwise mirrorDisjoint := by
        apply List.pairwise_map.mpr
        exact hmodel.2.2.imp (by
          intro a b hab
          exact (mirrorDisjoint_encode_iff a b).mpr hab)
      have hfresh := fresh_zero_of_pairwise _ hpair
      rcases hfresh with ⟨_hblock, _hvisible, hfreshTail⟩
      have hphaseModel := modelTrail_noBadFrom (x :: xs) hmodel
      have hphase := noBadFrom_map_encode PhaseState.empty
        (x :: xs) hmodel.1 hphaseModel
      rcases hphase with ⟨hphaseHead, hphaseTail⟩
      have hpRows :
          p.rows = (x :: xs).length := by
        simpa [p] using FineProfile.rows_modelFineProfile
          (x :: xs) hmodel hunmarked
      have htail := exactFineTrailExistsAux_complete (xs.map encode)
        (p.rows - 1) (encode x).beta b'
        (blockBit (encode x)) (encode x).visible
        (PhaseState.empty.shift (mirrorKind (encode x)))
        hchain (by simpa using hfreshTail)
        (fun r hr => hsupported r (by simp [hr]))
        hmatchTail hphaseTail (by
          simp only [List.length_map]
          rw [hpRows]
          simp)
      change exactFineTrailExists p = true
      simp only [exactFineTrailExists, List.any_eq_true]
      refine ⟨encode x, hcand, ?_⟩
      simp [hphaseHead, hconsume, htail]

theorem normalized_phaseFindExact_complete
    (rows : List MarkedRow) (fuel : Nat)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅)
    (hfirst : ∀ x xs, rows = x :: xs → x.row.start = 1)
    (hlen : rows.length ≤ fuel) :
    (phaseFindExact fuel (modelFineProfile rows).budget).isSome = true := by
  cases rows with
  | nil =>
      have hmatch := exactMatches_modelFineProfile [] hmodel hunmarked
      have hdone := exactMatches_nil_done hmatch
      cases fuel <;> simp [phaseFindExact, hdone]
  | cons x xs =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          let p := modelFineProfile (x :: xs)
          have hx : Admissible x := hmodel.1 x (by simp)
          have hstart : encode x ∈ startRows (mirrorKind (encode x)) := by
            rw [mirrorKind_encode x hx]
            apply encode_mem_startRows x hx
            exact hfirst x xs rfl
          have hchain : BucketChain (encode x).beta (xs.map encode) :=
            bucketChain_map_encode x xs
              (fun y hy => hmodel.1 y (by simp [hy])) hmodel.2.1
          have hpair :
              ((x :: xs).map encode).Pairwise mirrorDisjoint := by
            apply List.pairwise_map.mpr
            exact hmodel.2.2.imp (by
              intro a b hab
              exact (mirrorDisjoint_encode_iff a b).mpr hab)
          have hfresh : Fresh 0 0 (encode x :: xs.map encode) := by
            apply fresh_zero_of_pairwise
            exact hpair
          have hphaseModel := modelTrail_noBadFrom (x :: xs) hmodel
          have hphase := noBadFrom_map_encode PhaseState.empty
            (x :: xs) hmodel.1 hphaseModel
          have hsupported : AllSupported ((x :: xs).map encode) :=
            supported_map_encode (x :: xs) hmodel.1
          have hrSupported : Supported (mirrorKind (encode x)) :=
            hsupported (encode x) (by simp)
          have hmatch : ExactMatches p.budget ((x :: xs).map encode) := by
            simpa [p] using exactMatches_modelFineProfile (x :: xs)
              hmodel hunmarked
          have hm : Matches p.budget ((x :: xs).map encode) :=
            exactMatches_to_matches hmatch
          rcases consumeExact_of_exactMatches_cons hrSupported hmatch with
            ⟨b', hconsume, hmatchTail⟩
          have hcand : encode x ∈ exactStartCandidateRows p.budget :=
            mem_exactStartCandidateRows_of_consume
              hstart hrSupported hconsume
          have hphaseRequired :
              p.budget.fullNeed ≤
                p.budget.phaseFullCapacity PhaseState.empty :=
            requiredFull_le_phase hsupported hm hphase
          have hreset :
              2 * p.budget.resets ≤ p.budget.weight ∧
                p.budget.weight ≤ 4 * p.budget.resets :=
            reset_weight_feasible_of_matches hsupported hm
          have hcapacity :
              mirrorVisibleSum ((x :: xs).map encode) ≤ 120 := by
            calc
              mirrorVisibleSum ((x :: xs).map encode) =
                  ((x :: xs).map fun y => y.visibleMask.card).sum :=
                mirrorVisibleSum_map_encode (x :: xs) hmodel.1
              _ ≤ 120 := visible_card_sum_le_120 (x :: xs) hmodel.2.2
          have hrequired : p.budget.requiredVisible ≤ 120 := by
            have hle := requiredVisible_le_of_matches hsupported hm
            omega
          have hrec :
              (phaseFindExactAux buckets fuel (encode x).beta b'
                (blockBit (encode x)) (encode x).visible
                (kindVisible (mirrorKind (encode x)))
                (PhaseState.empty.shift
                  (mirrorKind (encode x)))).isSome = true :=
            phaseFindExactAux_complete (xs.map encode) fuel
              (encode x).beta b'
              (blockBit (encode x)) (encode x).visible
              (kindVisible (mirrorKind (encode x)))
              (PhaseState.empty.shift (mirrorKind (encode x)))
              hchain (by simpa using hfresh.2.2)
              (fun r hr => hsupported r (by simp [hr]))
              hmatchTail hphase.2 (by simpa using hlen)
              (by simpa [mirrorVisibleSum] using hcapacity)
          have hdone := consumeExact_ne_none_of_cons hrSupported hmatch
          cases hopt : phaseFindExactAux buckets fuel (encode x).beta b'
              (blockBit (encode x)) (encode x).visible
              (kindVisible (mirrorKind (encode x)))
              (PhaseState.empty.shift (mirrorKind (encode x))) with
          | none => simp [hopt] at hrec
          | some tail =>
              change (phaseFindExact (fuel + 1) p.budget).isSome = true
              simp only [phaseFindExact, hdone, Bool.false_eq_true,
                ↓reduceIte]
              simp only [decide_eq_true_eq, hrequired, hreset,
                hphaseRequired, and_self, ↓reduceIte]
              apply firstSome_isSome_of_mem _ hcand
              simp [hphase.1, hconsume, hopt]

theorem allPermsList_mem (σ : Perm6) : σ ∈ allPermsList := by
  native_decide +revert

theorem relabelMarkedRow_cancel (σ : Perm6) (x : MarkedRow) :
    relabelMarkedRow σ (relabelMarkedRow σ.symm x) = x := by
  rcases x with ⟨⟨p, L⟩, omitted⟩
  simp only [relabelMarkedRow, relabelRow]
  congr 2
  apply Equiv.ext
  intro i
  simp [relabelPerm_apply]

theorem relabelMirror_encode_unmarked (σ : Perm6) (x : MarkedRow)
    (hx : x.omitted = ∅) :
    relabelMirror σ (encode x) = encode (relabelMarkedRow σ x) := by
  rcases x with ⟨⟨p, L⟩, omitted⟩
  have homitted : omitted = ∅ := by simpa using hx
  subst omitted
  have hbits :
      bitsFinset (omittedBits (∅ : Finset (Fin 5))) = ∅ := by
    native_decide
  simp [relabelMirror, mkMirror, encode, relabelMarkedRow, relabelRow,
    rowOfLength, hbits]

theorem modelFineProfile_relabel (σ : Perm6) (rows : List MarkedRow) :
    modelFineProfile (rows.map (relabelMarkedRow σ)) =
      modelFineProfile rows := by
  simp [modelFineProfile, modelTally_map_relabel]

theorem normalizedPackedTrails_complete (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅)
    (hne : rows ≠ [])
    (hfirst : ∀ x xs, rows = x :: xs → x.row.start = 1) :
    packTrail (rows.map encode) ∈
      normalizedPackedTrails (modelFineProfile rows) := by
  have htrail := normalizedFineTrails_complete rows hmodel hunmarked hne hfirst
  exact List.mem_map.mpr ⟨rows.map encode, htrail, rfl⟩

theorem orientedPackedTrails_complete (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅)
    (hne : rows ≠ []) :
    packTrail (rows.map encode) ∈
      orientedPackedTrails (modelFineProfile rows) := by
  cases rows with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
      let normalized :=
        (x :: xs).map (relabelMarkedRow x.row.start.symm)
      have hmodel' : ModelTrail normalized := by
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          exact (admissible_relabel_iff _ z).mpr (hmodel.1 z hz)
        · exact (markedChain_map_relabel_iff _ _).mpr hmodel.2.1
        · exact (markedPairwise_map_relabel_iff _ _).mpr hmodel.2.2
      have hunmarked' : ∀ y ∈ normalized, y.omitted = ∅ := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        simpa using hunmarked z hz
      have hnormNe : normalized ≠ [] := by simp [normalized]
      have hnormFirst :
          ∀ y ys, normalized = y :: ys → y.row.start = 1 := by
        intro y ys heq
        have hy : y = relabelMarkedRow x.row.start.symm x := by
          simpa [normalized] using (congrArg List.head? heq).symm
        subst y
        exact relabelPerm_self_symm x.row.start
      have hpackedNorm := normalizedPackedTrails_complete normalized
        hmodel' hunmarked' hnormNe hnormFirst
      have hpEq :
          modelFineProfile normalized = modelFineProfile (x :: xs) :=
        modelFineProfile_relabel _ _
      rw [hpEq] at hpackedNorm
      unfold orientedPackedTrails
      apply List.mem_flatMap.mpr
      refine ⟨packTrail (normalized.map encode), hpackedNorm, ?_⟩
      apply List.mem_map.mpr
      refine ⟨x.row.start, allPermsList_mem x.row.start, ?_⟩
      unfold relabelPackedTrail
      apply congrArg packTrail
      simp only [packTrail, normalized, List.map_map]
      apply List.map_congr_left
      intro z hz
      have hz0 : z.omitted = ∅ := hunmarked z hz
      change
        relabelMirror x.row.start
            (encode (relabelMarkedRow x.row.start.symm z)) =
          encode z
      rw [relabelMirror_encode_unmarked _ _
        (by simpa using hz0)]
      rw [relabelMarkedRow_cancel]

theorem phaseFindExact_of_model (rows : List MarkedRow) (fuel : Nat)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅)
    (hlen : rows.length ≤ fuel) :
    (phaseFindExact fuel (modelFineProfile rows).budget).isSome = true := by
  cases rows with
  | nil =>
      exact normalized_phaseFindExact_complete [] fuel hmodel hunmarked
        (by simp) (by simpa using hlen)
  | cons x xs =>
      let normalized :=
        (x :: xs).map (relabelMarkedRow x.row.start.symm)
      have hmodel' : ModelTrail normalized := by
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          exact (admissible_relabel_iff _ z).mpr (hmodel.1 z hz)
        · exact (markedChain_map_relabel_iff _ _).mpr hmodel.2.1
        · exact (markedPairwise_map_relabel_iff _ _).mpr hmodel.2.2
      have hunmarked' : ∀ y ∈ normalized, y.omitted = ∅ := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        simpa using hunmarked z hz
      have hnormFirst :
          ∀ y ys, normalized = y :: ys → y.row.start = 1 := by
        intro y ys heq
        have hy : y = relabelMarkedRow x.row.start.symm x := by
          simpa [normalized] using (congrArg List.head? heq).symm
        subst y
        exact relabelPerm_self_symm x.row.start
      have h := normalized_phaseFindExact_complete normalized fuel hmodel'
        hunmarked' hnormFirst (by simpa [normalized] using hlen)
      rw [modelFineProfile_relabel] at h
      exact h

theorem phaseFindExact_oneLoop_of_model (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅)
    (hloops : 0 < (modelFineProfile rows).loops)
    (hlen : rows.length ≤ 30) :
    (phaseFindExact 30
      (modelFineProfile rows).oneLoop.budget).isSome = true := by
  have hloopTally : 0 < (modelTally rows).loops := by
    simpa [modelFineProfile] using hloops
  obtain ⟨chosen, hchosen, hkind⟩ :=
    exists_modelKind_loop_of_loops_pos rows hloopTally
  let kept := keepOneLoop chosen rows
  have hkeptModel : ModelTrail kept :=
    modelTrail_keepOneLoop chosen rows hmodel
  have hkeptUnmarked : ∀ x ∈ kept, x.omitted = ∅ := by
    intro x hx
    exact hunmarked x (List.mem_of_mem_filter hx)
  have htally := modelTally_keepOneLoop chosen hkind rows hchosen
    (modelTrail_nodup rows hmodel)
  have herased := modelTally_eraseLoops rows hmodel.1
  have hfine :
      modelFineProfile kept = (modelFineProfile rows).oneLoop := by
    unfold modelFineProfile FineProfile.oneLoop
    rw [htally, herased]
    simp [Tally.addKind]
  have hkeptLen : kept.length ≤ 30 :=
    (List.length_filter_le _ _).trans hlen
  have hfind := phaseFindExact_of_model kept 30 hkeptModel
    hkeptUnmarked hkeptLen
  rw [hfine] at hfind
  exact hfind

theorem canonicalForestSearchedFineProfiles_mem {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) (hu : u ≤ 20) :
    (canonicalForestTrails inst).map modelFineProfile ∈
      searchedFineProfileLists k τ u := by
  apply List.mem_filter.mpr
  refine ⟨canonicalForestFineProfiles_mem inst hu, ?_⟩
  apply List.all_eq_true.mpr
  intro p hp
  rcases List.mem_map.mp hp with ⟨rows, hrows, rfl⟩
  apply phaseFindExact_of_model rows k
  · exact canonicalForestTrails_modelTrail inst hrows
  · intro x hx
    apply canonicalForest_unmarked inst
    exact List.mem_flatten.mpr ⟨rows, hrows, hx⟩
  · calc
      rows.length ≤
          ((canonicalForestTrails inst).map List.length).sum := by
        apply List.single_le_sum
        · exact fun _ _ => Nat.zero_le _
        · exact List.mem_map.mpr ⟨rows, hrows, rfl⟩
      _ = (canonicalForestTrails inst).flatten.length := by simp
      _ = k := canonicalForestTrails_row_count inst

/-! ## Packed global joins -/

def packedBlockBits : List MirrorMarkedRow → Nat
  | [] => 0
  | r :: rs => blockBit r ||| packedBlockBits rs

def packedClassBits : List MirrorMarkedRow → Nat
  | [] => 0
  | r :: rs => r.visible ||| packedClassBits rs

theorem foldl_lor_eq (f : MirrorMarkedRow → Nat) :
    ∀ (rows : List MirrorMarkedRow) (initial : Nat),
      rows.foldl (fun bits r => bits ||| f r) initial =
        initial ||| rows.foldr (fun r bits => f r ||| bits) 0
  | [], initial => by simp
  | r :: rs, initial => by
      simp only [List.foldl_cons]
      rw [foldl_lor_eq f rs (initial ||| f r)]
      simp only [List.foldr_cons]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_lor]
      cases initial.testBit i <;>
        cases (f r).testBit i <;>
        cases (List.foldr (fun r bits => f r ||| bits) 0 rs).testBit i <;>
        decide

@[simp] theorem packTrail_blocks (rows : List MirrorMarkedRow) :
    (packTrail rows).blocks = packedBlockBits rows := by
  simp only [packTrail]
  rw [foldl_lor_eq blockBit rows 0]
  simp
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [packedBlockBits, ih]

@[simp] theorem packTrail_classes (rows : List MirrorMarkedRow) :
    (packTrail rows).classes = packedClassBits rows := by
  simp only [packTrail]
  rw [foldl_lor_eq (fun r => r.visible) rows 0]
  simp
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [packedClassBits, ih]

theorem land_lor_right (a b c : Nat) :
    a &&& (b ||| c) = (a &&& b) ||| (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide

theorem lor_eq_zero_iff (a b : Nat) :
    a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hab : ∀ i, a.testBit i = false ∧ b.testBit i = false := by
      intro i
      have hi := congrArg (fun n => n.testBit i) h
      simp only [Nat.testBit_lor, Nat.testBit_zero] at hi
      cases ha : a.testBit i <;> cases hb : b.testBit i <;>
        simp_all
    constructor <;>
      apply Nat.zero_of_testBit_eq_false <;>
      intro i
    · exact (hab i).1
    · exact (hab i).2
  · rintro ⟨rfl, rfl⟩
    rfl

theorem packedFresh_of_fresh :
    ∀ (rows : List MirrorMarkedRow) (usedBlocks usedClasses : Nat),
      Fresh usedBlocks usedClasses rows →
      packedFresh usedBlocks usedClasses (packTrail rows) = true
  | [], usedBlocks, usedClasses, _ => by
      simp [packedFresh, packedBlockBits, packedClassBits]
  | r :: rs, usedBlocks, usedClasses, hfresh => by
      rcases hfresh with ⟨hblock, hclass, htail⟩
      have ih := packedFresh_of_fresh rs
        (usedBlocks ||| blockBit r) (usedClasses ||| r.visible) htail
      have htailBlock :
          usedBlocks &&& packedBlockBits rs = 0 := by
        have h := congrArg (fun b => b = true) ih
        simp [packedFresh] at h
        have hz := h.1
        rw [lor_land_right] at hz
        exact (lor_eq_zero_iff _ _).mp hz |>.1
      have htailClass :
          usedClasses &&& packedClassBits rs = 0 := by
        have h := congrArg (fun b => b = true) ih
        simp [packedFresh] at h
        have hz := h.2
        rw [lor_land_right] at hz
        exact (lor_eq_zero_iff _ _).mp hz |>.1
      simp [packedFresh, packedBlockBits, packedClassBits,
        land_lor_right, hblock, hclass, htailBlock, htailClass]

theorem fresh_prefix :
    ∀ (rows rest : List MirrorMarkedRow) (usedBlocks usedClasses : Nat),
      Fresh usedBlocks usedClasses (rows ++ rest) →
      Fresh usedBlocks usedClasses rows
  | [], _rest, _usedBlocks, _usedClasses, _ => by simp [Fresh]
  | r :: rs, rest, usedBlocks, usedClasses, h => by
      rcases h with ⟨hb, hc, ht⟩
      exact ⟨hb, hc, fresh_prefix rs rest
        (usedBlocks ||| blockBit r) (usedClasses ||| r.visible) ht⟩

theorem fresh_after_pack :
    ∀ (rows rest : List MirrorMarkedRow) (usedBlocks usedClasses : Nat),
      Fresh usedBlocks usedClasses (rows ++ rest) →
      Fresh (usedBlocks ||| (packTrail rows).blocks)
        (usedClasses ||| (packTrail rows).classes) rest
  | [], rest, usedBlocks, usedClasses, h => by
      simpa [packedBlockBits, packedClassBits] using h
  | r :: rs, rest, usedBlocks, usedClasses, h => by
      rcases h with ⟨_hb, _hc, ht⟩
      have ih := fresh_after_pack rs rest
        (usedBlocks ||| blockBit r) (usedClasses ||| r.visible) ht
      simpa [packedBlockBits, packedClassBits, Nat.or_assoc] using ih

def joinedBlocks : Nat → List PackedTrail → Nat
  | used, [] => used
  | used, t :: ts => joinedBlocks (used ||| t.blocks) ts

def joinedClasses : Nat → List PackedTrail → Nat
  | used, [] => used
  | used, t :: ts => joinedClasses (used ||| t.classes) ts

theorem foldl_add_eq (f : α → Nat) :
    ∀ (xs : List α) (initial : Nat),
      xs.foldl (fun total x => total + f x) initial =
        initial + (xs.map f).sum
  | [], initial => by simp
  | x :: xs, initial => by
      simp only [List.foldl_cons]
      rw [foldl_add_eq f xs (initial + f x)]
      simp
      omega

theorem foldl_add_pos_of_mem (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (hpos : 0 < f x) :
    0 < xs.foldl (fun total y => total + f y) 0 := by
  rw [foldl_add_eq f xs 0]
  simp only [zero_add]
  have hle : f x ≤ (xs.map f).sum := by
    apply List.single_le_sum
    · exact fun _ _ => Nat.zero_le _
    · exact List.mem_map.mpr ⟨x, hx, rfl⟩
  omega

theorem foldl_if_add_eq (p : α → Bool) (f : α → Nat) :
    ∀ (xs : List α) (initial : Nat),
      xs.foldl (fun total x => if p x then total + f x else total) initial =
        xs.foldl (fun total x => total + if p x then f x else 0) initial
  | [], initial => rfl
  | x :: xs, initial => by
      simp only [List.foldl_cons]
      by_cases hp : p x = true
      · simp [hp, foldl_if_add_eq p f xs]
      · have hpfalse : p x = false := by
          cases h : p x <;> simp_all
        simp [hpfalse, foldl_if_add_eq p f xs]

theorem packedJoinCountAux_pos
    (checkPayload : Bool) (extra : Nat) :
    ∀ (chosen : List PackedTrail) (candidates : List (List PackedTrail))
      (usedBlocks usedClasses : Nat),
      List.Forall₂
        (fun t ts => t ∈ ts ∧ t = packTrail t.rows) chosen candidates →
      Fresh usedBlocks usedClasses
        (chosen.flatMap PackedTrail.rows) →
      (!checkPayload ||
        payloadPossible extra (joinedBlocks usedBlocks chosen)
          (joinedClasses usedClasses chosen)) = true →
      0 < packedJoinCountAux checkPayload extra candidates
        usedBlocks usedClasses
  | [], [], usedBlocks, usedClasses, _hmem, _hfresh, hpayload => by
      simp [packedJoinCountAux, joinedBlocks, joinedClasses] at hpayload ⊢
      rcases hpayload with hpayload | hpayload <;> simp [hpayload]
  | t :: chosen, candidates :: rest, usedBlocks, usedClasses,
      .cons hmem hmemTail, hfresh, hpayload => by
      simp only [List.flatMap_cons] at hfresh
      have hprefix := fresh_prefix t.rows
        (chosen.flatMap PackedTrail.rows) usedBlocks usedClasses hfresh
      have htFresh := packedFresh_of_fresh t.rows
        usedBlocks usedClasses hprefix
      have htailFresh := fresh_after_pack t.rows
        (chosen.flatMap PackedTrail.rows) usedBlocks usedClasses hfresh
      have hblocks :
          t.blocks = (packTrail t.rows).blocks :=
        congrArg PackedTrail.blocks hmem.2
      have hclasses :
          t.classes = (packTrail t.rows).classes :=
        congrArg PackedTrail.classes hmem.2
      have htail := packedJoinCountAux_pos checkPayload extra chosen rest
        (usedBlocks ||| t.blocks) (usedClasses ||| t.classes)
        hmemTail (by simpa only [hblocks, hclasses] using htailFresh)
        (by simpa [joinedBlocks, joinedClasses] using hpayload)
      have htPacked :
          packedFresh usedBlocks usedClasses t = true := by
        calc
          packedFresh usedBlocks usedClasses t =
              packedFresh usedBlocks usedClasses (packTrail t.rows) :=
            congrArg (packedFresh usedBlocks usedClasses) hmem.2
          _ = true := htFresh
      unfold packedJoinCountAux
      rw [foldl_if_add_eq
        (fun s => packedFresh usedBlocks usedClasses s)
        (fun s => packedJoinCountAux checkPayload extra rest
          (usedBlocks ||| s.blocks) (usedClasses ||| s.classes))]
      apply foldl_add_pos_of_mem
        (fun s =>
          if packedFresh usedBlocks usedClasses s then
            packedJoinCountAux checkPayload extra rest
              (usedBlocks ||| s.blocks) (usedClasses ||| s.classes)
          else 0)
        hmem.1
      simp only [htPacked, ↓reduceIte]
      exact htail
  | [], _ :: _, _, _, hmem, _, _ => by cases hmem
  | _ :: _, [], _, _, hmem, _, _ => by cases hmem

/-! ## Completeness of the payload-block search -/

theorem blockRows_complete (p : Perm6) :
    ∃ r ∈ blockRows,
      r.block = blockId (permWord p) ∧
      ∀ q ∈ fBlock p,
        r.visible.testBit (classId (permWord q)) = true := by
  native_decide +revert

theorem classId_surjective (c : Fin 120) :
    ∃ p : Perm6, classId (permWord p) = c.val := by
  native_decide +revert

theorem allClassBits_testBit (i : Nat) :
    allClassBits.testBit i = decide (i < 120) := by
  rw [show allClassBits = 2 ^ 120 - (0 + 1) by
    simp [allClassBits, Nat.shiftLeft_eq]]
  simpa using
    (Nat.testBit_two_pow_sub_succ (x := 0) (n := 120) (by omega) i)

def PayloadFreshBits (payload : Finset (Finset Perm6))
    (usedBlocks : Nat) : Prop :=
  ∀ p : Perm6, fBlock p ∈ payload →
    usedBlocks &&& (1 <<< blockId (permWord p)) = 0

def PayloadCoversBits (payload : Finset (Finset Perm6))
    (covered : Nat) : Prop :=
  ∀ c : Fin 120, covered.testBit c.val = false →
    ∃ p : Perm6, fBlock p ∈ payload ∧
      classId (permWord p) = c.val

theorem one_shift_land_eq_zero_iff (a b : Nat) :
    (1 <<< a) &&& (1 <<< b) = 0 ↔ a ≠ b := by
  constructor
  · intro hzero heq
    have ht := congrArg (fun n => n.testBit a) hzero
    simp [heq] at ht
  · intro hne
    apply Nat.zero_of_testBit_eq_false
    intro i
    simp only [Nat.testBit_land, testBit_one_shift]
    by_cases hia : i = a
    · subst i
      simp [hne]
    · simp [hia]

theorem payloadPossible_complete :
    ∀ (extra : Nat) (payload : Finset (Finset Perm6))
      (usedBlocks covered : Nat),
      payload.card = extra →
      PayloadFreshBits payload usedBlocks →
      PayloadCoversBits payload covered →
      payloadPossible extra usedBlocks covered = true
  | 0, payload, usedBlocks, covered, hcard, _hfresh, hcover => by
      have hpayload : payload = ∅ := Finset.card_eq_zero.mp hcard
      have hmask : covered &&& allClassBits = allClassBits := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_land, allClassBits_testBit]
        by_cases hi : i < 120
        · have hcovered : covered.testBit i = true := by
            cases hc : covered.testBit i with
            | false =>
                obtain ⟨p, hp, _⟩ := hcover ⟨i, hi⟩ hc
                rw [hpayload] at hp
                simp at hp
            | true => rfl
          simp [hi, hcovered]
        · simp [hi]
      simp [payloadPossible, hmask]
  | extra + 1, payload, usedBlocks, covered, hcard, hfresh, hcover => by
      unfold payloadPossible
      cases hmiss : firstMissingClass covered with
      | none => simp [hmiss]
      | some c =>
          have hcMem : c ∈ List.range 120 :=
            List.mem_of_find?_eq_some hmiss
          have hcLt : c < 120 := List.mem_range.mp hcMem
          have hcMissing : covered.testBit c = false := by
            have hfound := List.find?_some hmiss
            simpa using hfound
          obtain ⟨p, hpPayload, hpClass⟩ :=
            hcover ⟨c, hcLt⟩ hcMissing
          obtain ⟨r, hrRows, hrBlock, hrVisible⟩ :=
            blockRows_complete p
          have hpClass' : classId (permWord p) = c := by
            simpa using hpClass
          have hrClass : r.visible.testBit c = true := by
            rw [← hpClass']
            exact hrVisible p (self_mem_fBlock p)
          have hrFresh : usedBlocks &&& blockBit r = 0 := by
            unfold blockBit
            rw [hrBlock]
            exact hfresh p hpPayload
          let payload' := payload.erase (fBlock p)
          have hcard' : payload'.card = extra := by
            dsimp [payload']
            rw [Finset.card_erase_of_mem hpPayload]
            omega
          have hfresh' :
              PayloadFreshBits payload'
                (usedBlocks ||| blockBit r) := by
            intro q hq
            have hqPayload : fBlock q ∈ payload :=
              Finset.mem_of_mem_erase hq
            have hqNe : fBlock q ≠ fBlock p := by
              exact (Finset.mem_erase.mp hq).1
            have hidNe :
                blockId (permWord p) ≠ blockId (permWord q) := by
              intro hid
              apply hqNe
              exact (blockId_eq_iff_fBlock p q).mp hid |>.symm
            have hnew :
                blockBit r &&&
                    (1 <<< blockId (permWord q)) = 0 := by
              unfold blockBit
              rw [hrBlock]
              exact (one_shift_land_eq_zero_iff _ _).mpr hidNe
            rw [lor_land_right, hfresh q hqPayload, hnew]
            rfl
          have hcover' :
              PayloadCoversBits payload' (covered ||| r.visible) := by
            intro c' hc'
            have hbits :
                covered.testBit c'.val = false ∧
                  r.visible.testBit c'.val = false := by
              have hor := hc'
              simp only [Nat.testBit_lor] at hor
              cases hcovered : covered.testBit c'.val <;>
                cases hrvisible : r.visible.testBit c'.val <;>
                simp_all
            obtain ⟨q, hqPayload, hqClass⟩ :=
              hcover c' hbits.1
            refine ⟨q, ?_, hqClass⟩
            apply Finset.mem_erase.mpr
            refine ⟨?_, hqPayload⟩
            intro heq
            have hqMem : q ∈ fBlock p := by
              rw [← heq]
              exact self_mem_fBlock q
            have hvis := hrVisible q hqMem
            rw [hqClass] at hvis
            exact Bool.noConfusion (hbits.2.symm.trans hvis)
          have hrec := payloadPossible_complete extra payload'
            (usedBlocks ||| blockBit r) (covered ||| r.visible)
            hcard' hfresh' hcover'
          simp [hmiss]
          exact ⟨r, hrRows, ⟨hrFresh, hrClass⟩, hrec⟩

theorem visible_testBit_encode_iff (x : MarkedRow) (p : Perm6) :
    (encode x).visible.testBit (classId (permWord p)) = true ↔
      rClass p ∈ x.visibleMask := by
  rw [encode, visibleBits_eq_bitMask, testBit_bitMask]
  constructor
  · intro h
    have hm :
        classId (permWord p) ∈ visibleIdList x := by
      exact of_decide_eq_true h
    rcases List.mem_map.mp hm with ⟨i, hi, hid⟩
    apply Finset.mem_image.mpr
    have hi' := List.mem_filter.mp hi
    refine ⟨i, Finset.mem_filter.mpr
      ⟨by simpa using hi'.1, by simpa using hi'.2⟩, ?_⟩
    exact (classId_eq_iff_rClass _ _).mp hid
  · intro h
    rcases Finset.mem_image.mp h with ⟨i, hi, hclass⟩
    apply decide_eq_true
    apply List.mem_map.mpr
    refine ⟨i, ?_, ?_⟩
    · have hi' := Finset.mem_filter.mp hi
      exact List.mem_filter.mpr
        ⟨by simpa using hi'.1, by simpa using hi'.2⟩
    · apply (classId_eq_iff_rClass _ _).mpr
      exact hclass

theorem packedClassBits_false :
    ∀ (rows : List MirrorMarkedRow) (c : Nat),
      (packedClassBits rows).testBit c = false →
      ∀ r ∈ rows, r.visible.testBit c = false
  | [], c, _ => by simp
  | r :: rs, c, hbits => by
      have hhead : r.visible.testBit c = false := by
        simp only [packedClassBits, Nat.testBit_lor] at hbits
        cases hr : r.visible.testBit c <;>
          cases ht : (packedClassBits rs).testBit c <;>
          simp_all
      have htailBits :
          (packedClassBits rs).testBit c = false := by
        simp only [packedClassBits, Nat.testBit_lor] at hbits
        cases hr : r.visible.testBit c <;>
          cases ht : (packedClassBits rs).testBit c <;>
          simp_all
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact hhead
      · exact packedClassBits_false rs c htailBits s hs

theorem payloadFreshBits_of_rows
    (payload : Finset (Finset Perm6)) :
    ∀ rows : List MarkedRow,
      (∀ x ∈ rows, x.row.block ∉ payload) →
      PayloadFreshBits payload
        (packedBlockBits (rows.map encode))
  | [], _hfresh => by
      intro p _hp
      simp [packedBlockBits]
  | x :: xs, hfresh => by
      have hxFresh := hfresh x (by simp)
      have htailFresh :
          ∀ y ∈ xs, y.row.block ∉ payload :=
        fun y hy => hfresh y (by simp [hy])
      have ih := payloadFreshBits_of_rows payload xs htailFresh
      intro p hp
      have hblockNe : x.row.block ≠ fBlock p :=
        fun heq => hxFresh (heq ▸ hp)
      have hidNe :
          blockId (permWord x.row.start) ≠ blockId (permWord p) := by
        intro hid
        apply hblockNe
        exact (blockId_eq_iff_fBlock x.row.start p).mp hid
      have hhead :
          blockBit (encode x) &&&
              (1 <<< blockId (permWord p)) = 0 := by
        simpa [blockBit, encode] using
          (one_shift_land_eq_zero_iff
            (blockId (permWord x.row.start))
            (blockId (permWord p))).mpr hidNe
      simp only [List.map_cons, packedBlockBits]
      rw [lor_land_right, hhead, ih p hp]
      rfl

theorem payloadCoversBits_of_rows
    (payload : Finset (Finset Perm6)) (rows : List MarkedRow)
    (hblocks : payload ⊆ allFBlocks)
    (hcover : ∀ C ∈ allRClasses,
      (∀ x ∈ rows, C ∉ x.visibleMask) →
        ∃ B ∈ payload, ∃ p ∈ B, rClass p = C) :
    PayloadCoversBits payload
      (packedClassBits (rows.map encode)) := by
  intro c hc
  obtain ⟨q, hqClass⟩ := classId_surjective c
  have hmissing :
      ∀ x ∈ rows, rClass q ∉ x.visibleMask := by
    intro x hx hxmem
    have hrowFalse :=
      packedClassBits_false (rows.map encode) c.val hc
        (encode x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hrowTrue :=
      (visible_testBit_encode_iff x q).mpr hxmem
    rw [hqClass] at hrowTrue
    exact Bool.noConfusion (hrowFalse.symm.trans hrowTrue)
  obtain ⟨B, hBPayload, p, hpB, hpClass⟩ :=
    hcover (rClass q) (by simp [allRClasses]) hmissing
  have hBall : B ∈ allFBlocks := hblocks hBPayload
  rcases Finset.mem_image.mp hBall with ⟨s, _hs, hBs⟩
  have hpBlock : fBlock p = B := by
    have hpS : p ∈ fBlock s := by simpa [hBs] using hpB
    exact (fBlock_eq_of_mem s p hpS).trans hBs
  refine ⟨p, ?_, ?_⟩
  · simpa [hpBlock] using hBPayload
  · have hid :
        classId (permWord p) = classId (permWord q) :=
      (classId_eq_iff_rClass p q).mpr hpClass
    simpa [hqClass] using hid

def relabelBlockEmbedding (σ : Perm6) :
    Finset Perm6 ↪ Finset Perm6 :=
  (Finset.mapEmbedding (relabelPerm σ).toEmbedding).toEmbedding

def relabelPayload (σ : Perm6)
    (payload : Finset (Finset Perm6)) : Finset (Finset Perm6) :=
  payload.map (relabelBlockEmbedding σ)

theorem relabelPerm_cancel (σ p : Perm6) :
    relabelPerm σ (relabelPerm σ.symm p) = p := by
  apply Equiv.ext
  intro i
  simp [relabelPerm_apply]

theorem relabelPayload_card (σ : Perm6)
    (payload : Finset (Finset Perm6)) :
    (relabelPayload σ payload).card = payload.card := by
  simp [relabelPayload]

theorem relabelPayload_blocks (σ : Perm6)
    (payload : Finset (Finset Perm6))
    (hblocks : payload ⊆ allFBlocks) :
    relabelPayload σ payload ⊆ allFBlocks := by
  intro B' hB'
  rcases Finset.mem_map.mp hB' with ⟨B, hB, rfl⟩
  have hBall := hblocks hB
  rcases Finset.mem_image.mp hBall with ⟨p, _hp, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨relabelPerm σ p, Finset.mem_univ _, ?_⟩
  simpa [relabelBlockEmbedding] using (fBlock_relabel σ p).symm

theorem relabelPayload_fresh (σ : Perm6)
    (payload : Finset (Finset Perm6)) (rows : List MarkedRow)
    (hfresh : ∀ x ∈ rows, x.row.block ∉ payload) :
    ∀ y ∈ rows.map (relabelMarkedRow σ),
      y.row.block ∉ relabelPayload σ payload := by
  intro y hy hyPayload
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp hyPayload with ⟨B, hB, hEq⟩
  have hEq' :
      relabelBlockEmbedding σ B =
        relabelBlockEmbedding σ x.row.block := by
    change B.map (relabelPerm σ).toEmbedding =
      x.row.block.map (relabelPerm σ).toEmbedding
    rw [rowBlock_relabel]
    exact hEq
  have hBx : B = x.row.block :=
    (relabelBlockEmbedding σ).injective hEq'
  exact hfresh x hx (hBx ▸ hB)

theorem relabelPayload_cover (σ : Perm6)
    (payload : Finset (Finset Perm6)) (rows : List MarkedRow)
    (hcover : ∀ C ∈ allRClasses,
      (∀ x ∈ rows, C ∉ x.visibleMask) →
        ∃ B ∈ payload, ∃ p ∈ B, rClass p = C) :
    ∀ C ∈ allRClasses,
      (∀ y ∈ rows.map (relabelMarkedRow σ),
        C ∉ y.visibleMask) →
        ∃ B ∈ relabelPayload σ payload,
          ∃ p ∈ B, rClass p = C := by
  intro C hCall hmissing
  rcases Finset.mem_image.mp hCall with ⟨q, _hq, hqC⟩
  let q₀ := relabelPerm σ.symm q
  have hmissing₀ :
      ∀ x ∈ rows, rClass q₀ ∉ x.visibleMask := by
    intro x hx hxClass
    apply hmissing (relabelMarkedRow σ x)
      (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [← markedVisibleMask_relabel]
    apply Finset.mem_map.mpr
    refine ⟨rClass q₀, hxClass, ?_⟩
    change (rClass q₀).map (relabelPerm σ).toEmbedding = C
    rw [rClass_relabel, relabelPerm_cancel, hqC]
  obtain ⟨B, hB, p, hpB, hpClass⟩ :=
    hcover (rClass q₀) (by simp [allRClasses]) hmissing₀
  refine ⟨relabelBlockEmbedding σ B, ?_, relabelPerm σ p, ?_, ?_⟩
  · exact Finset.mem_map.mpr ⟨B, hB, rfl⟩
  · apply Finset.mem_map.mpr
    exact ⟨p, hpB, rfl⟩
  · rw [← rClass_relabel, hpClass, rClass_relabel,
      relabelPerm_cancel, hqC]

theorem relabelForest_payloadPossible {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra) (σ : Perm6) :
    let rows :=
      (canonicalForestTrails inst).flatten.map (relabelMarkedRow σ)
    payloadPossible extra
      (packedBlockBits (rows.map encode))
      (packedClassBits (rows.map encode)) = true := by
  intro rows
  let payload := relabelPayload σ inst.payloadBlocks
  have hcard : payload.card = extra := by
    rw [relabelPayload_card]
    exact inst.payload_card
  have hrowFresh :
      ∀ y ∈ rows, y.row.block ∉ payload := by
    apply relabelPayload_fresh
    intro x hx
    apply inst.payload_fresh x
    exact (canonicalForestTrails_perm inst).mem_iff.mp hx
  have hblocks : payload ⊆ allFBlocks :=
    relabelPayload_blocks σ inst.payloadBlocks inst.payload_blocks
  have hcover : ∀ C ∈ allRClasses,
      (∀ y ∈ rows, C ∉ y.visibleMask) →
        ∃ B ∈ payload, ∃ p ∈ B, rClass p = C := by
    apply relabelPayload_cover
    intro C hC hmissing
    apply inst.payload_cover C hC
    intro x hx
    apply hmissing x
    exact (canonicalForestTrails_perm inst).mem_iff.mpr hx
  exact payloadPossible_complete extra payload
    (packedBlockBits (rows.map encode))
    (packedClassBits (rows.map encode))
    hcard
    (payloadFreshBits_of_rows payload rows hrowFresh)
    (payloadCoversBits_of_rows payload rows hblocks hcover)

def packedModelTrails (trails : List (List MarkedRow)) :
    List PackedTrail :=
  trails.map fun rows => packTrail (rows.map encode)

theorem packedBlockBits_append :
    ∀ xs ys : List MirrorMarkedRow,
      packedBlockBits (xs ++ ys) =
        packedBlockBits xs ||| packedBlockBits ys
  | [], ys => by simp [packedBlockBits]
  | x :: xs, ys => by
      simp only [List.cons_append, packedBlockBits]
      rw [packedBlockBits_append xs ys]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_lor]
      cases (blockBit x).testBit i <;>
        cases (packedBlockBits xs).testBit i <;>
        cases (packedBlockBits ys).testBit i <;>
        decide

theorem packedClassBits_append :
    ∀ xs ys : List MirrorMarkedRow,
      packedClassBits (xs ++ ys) =
        packedClassBits xs ||| packedClassBits ys
  | [], ys => by simp [packedClassBits]
  | x :: xs, ys => by
      simp only [List.cons_append, packedClassBits]
      rw [packedClassBits_append xs ys]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_lor]
      cases x.visible.testBit i <;>
        cases (packedClassBits xs).testBit i <;>
        cases (packedClassBits ys).testBit i <;>
        decide

theorem joinedBlocks_packedModelTrails :
    ∀ (trails : List (List MarkedRow)) (used : Nat),
      joinedBlocks used (packedModelTrails trails) =
        used ||| packedBlockBits (trails.flatten.map encode)
  | [], used => by simp [joinedBlocks, packedModelTrails, packedBlockBits]
  | rows :: trails, used => by
      simp only [packedModelTrails, List.map_cons, joinedBlocks,
        packTrail_blocks, List.flatten_cons, List.map_append]
      rw [show joinedBlocks
          (used ||| packedBlockBits (rows.map encode))
          (trails.map fun rows => packTrail (rows.map encode)) =
            (used ||| packedBlockBits (rows.map encode)) |||
              packedBlockBits (trails.flatten.map encode) by
        simpa [packedModelTrails] using
          joinedBlocks_packedModelTrails trails
            (used ||| packedBlockBits (rows.map encode))]
      rw [packedBlockBits_append]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_lor]
      cases used.testBit i <;>
        cases (packedBlockBits (List.map encode rows)).testBit i <;>
        cases (packedBlockBits (List.map encode trails.flatten)).testBit i <;>
        decide

theorem joinedClasses_packedModelTrails :
    ∀ (trails : List (List MarkedRow)) (used : Nat),
      joinedClasses used (packedModelTrails trails) =
        used ||| packedClassBits (trails.flatten.map encode)
  | [], used => by simp [joinedClasses, packedModelTrails, packedClassBits]
  | rows :: trails, used => by
      simp only [packedModelTrails, List.map_cons, joinedClasses,
        packTrail_classes, List.flatten_cons, List.map_append]
      rw [show joinedClasses
          (used ||| packedClassBits (rows.map encode))
          (trails.map fun rows => packTrail (rows.map encode)) =
            (used ||| packedClassBits (rows.map encode)) |||
              packedClassBits (trails.flatten.map encode) by
        simpa [packedModelTrails] using
          joinedClasses_packedModelTrails trails
            (used ||| packedClassBits (rows.map encode))]
      rw [packedClassBits_append]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_lor]
      cases used.testBit i <;>
        cases (packedClassBits (List.map encode rows)).testBit i <;>
        cases (packedClassBits (List.map encode trails.flatten)).testBit i <;>
        decide

theorem modelTrail_relabel (σ : Perm6) (rows : List MarkedRow)
    (hmodel : ModelTrail rows) :
    ModelTrail (rows.map (relabelMarkedRow σ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact (admissible_relabel_iff _ x).mpr (hmodel.1 x hx)
  · exact (markedChain_map_relabel_iff _ _).mpr hmodel.2.1
  · exact (markedPairwise_map_relabel_iff _ _).mpr hmodel.2.2

theorem unmarked_relabel (σ : Perm6) (rows : List MarkedRow)
    (hunmarked : ∀ x ∈ rows, x.omitted = ∅) :
    ∀ y ∈ rows.map (relabelMarkedRow σ), y.omitted = ∅ := by
  intro y hy
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  simpa using hunmarked x hx

theorem packedLaterCandidates_complete (σ : Perm6) :
    ∀ trails : List (List MarkedRow),
      (∀ rows ∈ trails, ModelTrail rows) →
      (∀ rows ∈ trails, ∀ x ∈ rows, x.omitted = ∅) →
      (∀ rows ∈ trails, rows ≠ []) →
      List.Forall₂
        (fun t candidates =>
          t ∈ candidates ∧ t = packTrail t.rows)
        (packedModelTrails
          (trails.map fun rows => rows.map (relabelMarkedRow σ)))
        (trails.map fun rows =>
          orientedPackedTrails (modelFineProfile rows))
  | [], _hmodel, _hunmarked, _hne => by
      simp [packedModelTrails]
  | rows :: trails, hmodel, hunmarked, hne => by
      have hrModel := hmodel rows (by simp)
      have hrUnmarked : ∀ x ∈ rows, x.omitted = ∅ :=
        fun x hx => hunmarked rows (by simp) x hx
      have hrNe := hne rows (by simp)
      have hrModel' := modelTrail_relabel σ rows hrModel
      have hrUnmarked' := unmarked_relabel σ rows hrUnmarked
      have hrCandidate := orientedPackedTrails_complete
        (rows.map (relabelMarkedRow σ))
        hrModel' hrUnmarked' (by simpa using hrNe)
      rw [modelFineProfile_relabel] at hrCandidate
      have htail := packedLaterCandidates_complete σ trails
        (fun t ht => hmodel t (by simp [ht]))
        (fun t ht x hx => hunmarked t (by simp [ht]) x hx)
        (fun t ht => hne t (by simp [ht]))
      simp only [List.map_cons, packedModelTrails]
      exact .cons ⟨hrCandidate, rfl⟩ htail

@[simp] theorem packedModelTrails_flatMap_rows
    (trails : List (List MarkedRow)) :
    (packedModelTrails trails).flatMap PackedTrail.rows =
      trails.flatten.map encode := by
  induction trails with
  | nil => rfl
  | cons rows trails ih =>
      unfold packedModelTrails at *
      simp only [List.map_cons, List.flatMap_cons, packTrail,
        List.flatten_cons, List.map_append] at *
      exact congrArg (fun tail => rows.map encode ++ tail) ih

theorem forest_implies_sharpPayloadCount_pos {k τ u extra : Nat}
    (inst : ForestInstance k τ u extra)
    (hk : 0 < k) (hu : u ≤ 20) :
    0 < sharpPayloadCount k τ u extra := by
  let trails := canonicalForestTrails inst
  let profiles := trails.map modelFineProfile
  have hprofiles : profiles ∈ searchedFineProfileLists k τ u := by
    simpa [profiles, trails] using
      canonicalForestSearchedFineProfiles_mem inst hu
  have htrailsNe : trails ≠ [] := by
    intro hnil
    have hrows := canonicalForestTrails_row_count inst
    rw [show canonicalForestTrails inst = [] by simpa [trails] using hnil] at hrows
    simp at hrows
    omega
  cases htrails : trails with
  | nil => contradiction
  | cons first rest =>
      have hfirstMem : first ∈ canonicalForestTrails inst := by
        rw [← show trails = canonicalForestTrails inst by rfl, htrails]
        simp
      have hfirstNe := canonicalForestTrails_ne_nil inst hfirstMem
      cases hfirst : first with
      | nil => contradiction
      | cons x xs =>
          let σ := x.row.start.symm
          let transformedFirst :=
            (x :: xs).map (relabelMarkedRow σ)
          let transformedRest :=
            rest.map fun rows => rows.map (relabelMarkedRow σ)
          let transformedTrails := transformedFirst :: transformedRest
          let firstPacked :=
            packTrail (transformedFirst.map encode)
          let chosenRest := packedModelTrails transformedRest
          have hmodel :
              ∀ rows ∈ first :: rest, ModelTrail rows := by
            intro rows hrows
            apply canonicalForestTrails_modelTrail inst
            rw [← show trails = canonicalForestTrails inst by rfl, htrails]
            exact hrows
          have hunmarked :
              ∀ rows ∈ first :: rest, ∀ y ∈ rows, y.omitted = ∅ := by
            intro rows hrows y hy
            apply canonicalForest_unmarked inst
            exact List.mem_flatten.mpr
              ⟨rows, by
                rw [← show trails = canonicalForestTrails inst by rfl,
                  htrails]
                exact hrows, hy⟩
          have hfirstModel : ModelTrail (x :: xs) := by
            simpa [hfirst] using hmodel first (by simp)
          have hfirstUnmarked :
              ∀ y ∈ x :: xs, y.omitted = ∅ := by
            intro y hy
            exact hunmarked first (by simp) y (by simpa [hfirst] using hy)
          have htransformedFirstModel : ModelTrail transformedFirst :=
            modelTrail_relabel σ (x :: xs) hfirstModel
          have htransformedFirstUnmarked :
              ∀ y ∈ transformedFirst, y.omitted = ∅ :=
            unmarked_relabel σ (x :: xs) hfirstUnmarked
          have htransformedFirstNe : transformedFirst ≠ [] := by
            simp [transformedFirst]
          have htransformedFirstStart :
              ∀ y ys, transformedFirst = y :: ys →
                y.row.start = 1 := by
            intro y ys heq
            have hy :
                y = relabelMarkedRow σ x := by
              simpa [transformedFirst] using (congrArg List.head? heq).symm
            subst y
            exact relabelPerm_self_symm x.row.start
          have hfirstCandidate :
              firstPacked ∈
                normalizedPackedTrails (modelFineProfile (x :: xs)) := by
            have h := normalizedPackedTrails_complete transformedFirst
              htransformedFirstModel htransformedFirstUnmarked
              htransformedFirstNe htransformedFirstStart
            rw [modelFineProfile_relabel] at h
            exact h
          have hrestCandidates :
              List.Forall₂
                (fun t candidates =>
                  t ∈ candidates ∧ t = packTrail t.rows)
                chosenRest
                (rest.map fun rows =>
                  orientedPackedTrails (modelFineProfile rows)) := by
            apply packedLaterCandidates_complete σ rest
            · intro rows hrows
              exact hmodel rows (by simp [hrows])
            · intro rows hrows y hy
              exact hunmarked rows (by simp [hrows]) y hy
            · intro rows hrows
              apply canonicalForestTrails_ne_nil inst
              rw [← show trails = canonicalForestTrails inst by rfl,
                htrails]
              simp [hrows]
          have hpairRelabel :
              ((canonicalForestTrails inst).flatten.map
                (relabelMarkedRow σ)).Pairwise MarkedDisjoint := by
            exact (markedPairwise_map_relabel_iff σ _).mpr
              (canonicalForestTrails_pairwise inst)
          have hpairMirror :
              (((canonicalForestTrails inst).flatten.map
                (relabelMarkedRow σ)).map encode).Pairwise
                  mirrorDisjoint := by
            apply List.pairwise_map.mpr
            exact hpairRelabel.imp (by
              intro a b hab
              exact (mirrorDisjoint_encode_iff a b).mpr hab)
          have hfreshRows :=
            fresh_zero_of_pairwise _ hpairMirror
          have hfreshAll :
              Fresh 0 0
                ((firstPacked :: chosenRest).flatMap
                  PackedTrail.rows) := by
            have hflat :
                transformedTrails.flatten =
                  (canonicalForestTrails inst).flatten.map
                    (relabelMarkedRow σ) := by
              simp [transformedTrails, transformedFirst, transformedRest,
                htrails, hfirst, trails, List.map_flatten]
            have hfreshTransformed :
                Fresh 0 0 (transformedTrails.flatten.map encode) := by
              rw [hflat]
              exact hfreshRows
            have hpacked :
                (packedModelTrails transformedTrails).flatMap
                    PackedTrail.rows =
                  transformedTrails.flatten.map encode :=
              packedModelTrails_flatMap_rows transformedTrails
            rw [show firstPacked :: chosenRest =
                packedModelTrails transformedTrails by
              simp [firstPacked, chosenRest, transformedTrails,
                packedModelTrails]]
            rw [hpacked]
            exact hfreshTransformed
          have hfreshRest :
              Fresh firstPacked.blocks firstPacked.classes
                (chosenRest.flatMap PackedTrail.rows) := by
            have h := fresh_after_pack firstPacked.rows
              (chosenRest.flatMap PackedTrail.rows) 0 0 hfreshAll
            simpa [firstPacked] using h
          have hpayloadAll :
              payloadPossible extra
                (joinedBlocks 0 (firstPacked :: chosenRest))
                (joinedClasses 0 (firstPacked :: chosenRest)) = true := by
            have hp := relabelForest_payloadPossible inst σ
            have hflat :
                transformedTrails.flatten =
                  (canonicalForestTrails inst).flatten.map
                    (relabelMarkedRow σ) := by
              simp [transformedTrails, transformedFirst, transformedRest,
                htrails, hfirst, trails, List.map_flatten]
            have hb := joinedBlocks_packedModelTrails transformedTrails 0
            have hc := joinedClasses_packedModelTrails transformedTrails 0
            rw [show firstPacked :: chosenRest =
                packedModelTrails transformedTrails by
              simp [firstPacked, chosenRest, transformedTrails,
                packedModelTrails]]
            rw [hb, hc]
            simp only [Nat.zero_or]
            rw [hflat]
            exact hp
          have hjoin :
              0 < packedJoinCountAux true extra
                (rest.map fun rows =>
                  orientedPackedTrails (modelFineProfile rows))
                firstPacked.blocks firstPacked.classes := by
            apply packedJoinCountAux_pos true extra chosenRest
              (rest.map fun rows =>
                orientedPackedTrails (modelFineProfile rows))
              firstPacked.blocks firstPacked.classes
              hrestCandidates hfreshRest
            simpa [joinedBlocks, joinedClasses] using hpayloadAll
          have hforest :
              0 < packedForestCount profiles extra true := by
            have hprofilesEq :
                profiles =
                  modelFineProfile (x :: xs) ::
                    rest.map modelFineProfile := by
              simp [profiles, htrails, hfirst]
            rw [hprofilesEq]
            simp only [packedForestCount]
            simp only [List.map_map, Function.comp_apply]
            apply foldl_add_pos_of_mem
              (fun t => packedJoinCountAux true extra
                (rest.map fun rows =>
                  orientedPackedTrails (modelFineProfile rows))
                t.blocks t.classes)
              hfirstCandidate
            simpa using hjoin
          unfold sharpPayloadCount
          apply foldl_add_pos_of_mem
            (fun ps => packedForestCount ps extra true)
            hprofiles hforest

/-! ## Audited sharp slices -/

def m4Profile (r : Nat) : FineProfile :=
  FineProfile.mk 16 6 14 (6 - r)

def fineTrailWord (rows : List MirrorMarkedRow) : List Nat :=
  rows.map fun x => x.lengthCode.val + 1

theorem m2_sharp_base_counts :
    sharpBaseCount 26 3 10 = 0 ∧
    sharpBaseCount 25 3 9 = 0 ∧
    sharpBaseCount 24 3 8 = 16 := by
  native_decide

theorem m2_sharp_payload_counts :
    sharpPayloadCount 26 3 10 0 = 0 ∧
    sharpPayloadCount 25 3 9 1 = 0 ∧
    sharpPayloadCount 24 3 8 2 = 0 := by
  native_decide

theorem m3_sharp_base_counts :
    sharpBaseCount 27 2 15 = 0 ∧
    sharpBaseCount 26 2 14 = 0 ∧
    sharpBaseCount 25 2 13 = 0 ∧
    sharpBaseCount 24 2 12 = 0 ∧
    sharpBaseCount 23 2 11 = 2 ∧
    sharpBaseCount 22 2 10 = 0 ∧
    sharpBaseCount 21 2 9 = 0 ∧
    sharpBaseCount 20 2 8 = 19 := by
  native_decide

/-- At `r = 4` the two canonical pairs represent four ordered pairs,
because their two trail charges are unequal. -/
theorem m3_r4_ordered_pair_count :
    2 * sharpBaseCount 23 2 11 = 4 := by
  have h := m3_sharp_base_counts
  omega

theorem m3_sharp_payload_counts :
    sharpPayloadCount 27 2 15 0 = 0 ∧
    sharpPayloadCount 26 2 14 1 = 0 ∧
    sharpPayloadCount 25 2 13 2 = 0 ∧
    sharpPayloadCount 24 2 12 3 = 0 ∧
    sharpPayloadCount 23 2 11 4 = 0 ∧
    sharpPayloadCount 22 2 10 5 = 0 ∧
    sharpPayloadCount 21 2 9 6 = 0 ∧
    sharpPayloadCount 20 2 8 7 = 0 := by
  native_decide

theorem m4_fine_profile_list (r : Nat) (hr : r < 7) :
    fineProfileLists (28 - r) 1 (20 - r) =
      [[m4Profile r]] := by
  interval_cases r <;> native_decide

theorem m4_one_loop_phase_empty :
    phaseFindExact 30 (m4Profile 5).budget = none := by
  native_decide

theorem m4_sharp_base_count :
    sharpBaseCount 22 1 14 = 2 := by
  native_decide

theorem m4_skeleton_words :
    (normalizedFineTrails (m4Profile 6)).map fineTrailWord =
      [[5,5,5,3,5,5,3,5,5,2,5,5,2,5,5,3,5,5,3,5,5,5],
       [5,5,5,3,5,5,3,5,5,2,5,5,2,5,5,3,5,5,3,5,5,5]] := by
  native_decide

theorem m4_sharp_payload_count :
    sharpPayloadCount 22 1 14 6 = 0 := by
  native_decide

theorem no_forest_of_sharpPayloadCount_zero {k τ u extra : Nat}
    (hk : 0 < k) (hu : u ≤ 20)
    (hzero : sharpPayloadCount k τ u extra = 0)
    (inst : ForestInstance k τ u extra) : False := by
  have hpos := forest_implies_sharpPayloadCount_pos inst hk hu
  omega

theorem m2_sharp_payload_zero (r : Nat) (hr : r < 3) :
    sharpPayloadCount (26 - r) 3 (10 - r) r = 0 := by
  rcases m2_sharp_payload_counts with ⟨h0, h1, h2⟩
  interval_cases r <;> norm_num at *
  · exact h0
  · exact h1
  · exact h2

theorem m3_sharp_payload_zero (r : Nat) (hr : r < 8) :
    sharpPayloadCount (27 - r) 2 (15 - r) r = 0 := by
  rcases m3_sharp_payload_counts with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  interval_cases r <;> norm_num at *
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem no_m2_sharp_forest (r : Nat) (hr : r < 3)
    (inst : ForestInstance (26 - r) 3 (10 - r) r) : False :=
  no_forest_of_sharpPayloadCount_zero (by omega) (by omega)
    (m2_sharp_payload_zero r hr) inst

theorem no_m3_sharp_forest (r : Nat) (hr : r < 8)
    (inst : ForestInstance (27 - r) 2 (15 - r) r) : False :=
  no_forest_of_sharpPayloadCount_zero (by omega) (by omega)
    (m3_sharp_payload_zero r hr) inst

theorem no_m4_loop_forest (r : Nat) (hr : r < 6)
    (inst : ForestInstance (28 - r) 1 (20 - r) r) : False := by
  have hmem := canonicalForestFineProfiles_mem inst (by omega)
  rw [m4_fine_profile_list r (by omega)] at hmem
  have hEq :
      (canonicalForestTrails inst).map modelFineProfile =
        [m4Profile r] := by
    simpa using hmem
  have hpMem :
      m4Profile r ∈
        (canonicalForestTrails inst).map modelFineProfile := by
    rw [hEq]
    simp
  rcases List.mem_map.mp hpMem with ⟨rows, hrows, hprofile⟩
  have hmodel := canonicalForestTrails_modelTrail inst hrows
  have hunmarked : ∀ x ∈ rows, x.omitted = ∅ := by
    intro x hx
    apply canonicalForest_unmarked inst
    exact List.mem_flatten.mpr ⟨rows, hrows, hx⟩
  have hloops : 0 < (modelFineProfile rows).loops := by
    rw [hprofile]
    simp [m4Profile]
    omega
  have hlen : rows.length ≤ 30 := by
    calc
      rows.length ≤
          ((canonicalForestTrails inst).map List.length).sum := by
        apply List.single_le_sum
        · exact fun _ _ => Nat.zero_le _
        · exact List.mem_map.mpr ⟨rows, hrows, rfl⟩
      _ = (canonicalForestTrails inst).flatten.length := by simp
      _ = 28 - r := canonicalForestTrails_row_count inst
      _ ≤ 30 := by omega
  have hfind := phaseFindExact_oneLoop_of_model rows hmodel
    hunmarked hloops hlen
  have hone : (m4Profile r).oneLoop = m4Profile 5 := by
    simp [FineProfile.oneLoop, m4Profile]
  rw [hprofile, hone, m4_one_loop_phase_empty] at hfind
  contradiction

theorem no_m4_sharp_forest (r : Nat) (hr : r < 7)
    (inst : ForestInstance (28 - r) 1 (20 - r) r) : False := by
  by_cases hsmall : r < 6
  · exact no_m4_loop_forest r hsmall inst
  · have hr6 : r = 6 := by omega
    subst r
    exact no_forest_of_sharpPayloadCount_zero (by omega) (by omega)
      m4_sharp_payload_count inst

end Superperm6.Section57Closure
