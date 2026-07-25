import Section57Closure.SharpSlices
import Superperm6.CoarsenBridge

/-!
# Capacity compositions and elimination of the positive-hole families

The certified one-trail bounds are composed here at the level of exact
histograms.  The dynamic program remembers only charge and represented
omission runs; its local entries are justified by `trail_rows_le_B`,
`phi_cap`, and `two_mark_cap`.  The only histograms not already present in
those tables have three represented runs and charge at most five; a small
phase-search batch verifies the required `B` bound for them.
-/

namespace Superperm6.Section57Closure

open Superperm6
open SearchCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-! ## Exact local histograms -/

def tallyRuns (t : Tally) : Nat :=
  t.single1 + t.single2 + t.single3 + 2 * t.double

def kindRuns : Kind → Nat
  | .single _ => 1
  | .double => 2
  | _ => 0

theorem tallyRuns_addKind (t : Tally) {k : Kind} (hk : Supported k) :
    tallyRuns (t.addKind k) = tallyRuns t + kindRuns k := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tallyRuns, Tally.addKind, kindRuns] <;> omega

theorem admissible_omissionRuns_eq_kindRuns
    (x : MarkedRow) (hx : Admissible x) :
    x.omissionRuns = kindRuns (modelKind x) := by
  rcases x with ⟨⟨p, L⟩, s⟩
  have h := (show
      Admissible (⟨rowOfLength 1 L, s⟩ : MarkedRow) →
        (⟨rowOfLength 1 L, s⟩ : MarkedRow).omissionRuns =
          kindRuns (modelKind ⟨rowOfLength 1 L, s⟩) by
      native_decide +revert)
  simpa [Admissible, MarkedRow.OmissionsInterior,
    MarkedRow.omissionRuns, MarkedRow.charge, Row.length, rowOfLength,
    modelKind, kindRuns] using h hx

theorem omissionRuns_sum_eq_tallyRuns (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x) :
    (rows.map MarkedRow.omissionRuns).sum =
      tallyRuns (modelTally rows) := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
      have hx := admissible_omissionRuns_eq_kindRuns x
        (hadm x (by simp))
      have hs := admissible_kind_supported x (hadm x (by simp))
      simp only [List.map_cons, List.sum_cons, modelTally]
      rw [tallyRuns_addKind _ hs, hx,
        ih (fun y hy => hadm y (by simp [hy]))]
      omega

structure MarkShape where
  single1 : Nat
  single2 : Nat
  single3 : Nat
  double : Nat
  deriving DecidableEq, Repr

def MarkShape.runs (p : MarkShape) : Nat :=
  p.single1 + p.single2 + p.single3 + 2 * p.double

def MarkShape.charge (p : MarkShape) : Nat :=
  p.single1 + 2 * p.single2 + 3 * p.single3 + 2 * p.double

def markShapes : List MarkShape :=
  (List.range 4).flatMap fun s1 =>
    (List.range 4).flatMap fun s2 =>
      (List.range 4).flatMap fun s3 =>
        (List.range 2).filterMap fun d =>
          let p : MarkShape := ⟨s1, s2, s3, d⟩
          if p.runs ≤ 3 then some p else none

structure LocalShape where
  resets : Nat
  weight : Nat
  loops : Nat
  single1 : Nat
  single2 : Nat
  single3 : Nat
  double : Nat
  deriving DecidableEq, Repr

def LocalShape.mark (s : LocalShape) : MarkShape :=
  ⟨s.single1, s.single2, s.single3, s.double⟩

def LocalShape.runs (s : LocalShape) : Nat := s.mark.runs

def LocalShape.charge (s : LocalShape) : Nat :=
  s.weight + s.loops + s.mark.charge

def LocalShape.nonfullRows (s : LocalShape) : Nat :=
  s.resets + s.loops + s.single1 + s.single2 + s.single3 + s.double

def localShapeOf (rows : List MarkedRow) : LocalShape :=
  let t := modelTally rows
  ⟨t.resets, t.weight, t.loops, t.single1, t.single2, t.single3, t.double⟩

@[simp] theorem LocalShape.runs_localShapeOf (rows : List MarkedRow) :
    (localShapeOf rows).runs = tallyRuns (modelTally rows) := rfl

@[simp] theorem LocalShape.charge_localShapeOf (rows : List MarkedRow) :
    (localShapeOf rows).charge = tallyCharge (modelTally rows) := by
  simp [localShapeOf, LocalShape.charge, LocalShape.mark,
    MarkShape.charge, tallyCharge]
  omega

theorem LocalShape.charge_localShapeOf_eq (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x) :
    (localShapeOf rows).charge =
      (rows.map MarkedRow.charge).sum := by
  rw [LocalShape.charge_localShapeOf, charge_sum_eq_tally rows hadm]

theorem LocalShape.runs_localShapeOf_eq (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x) :
    (localShapeOf rows).runs =
      (rows.map MarkedRow.omissionRuns).sum := by
  rw [LocalShape.runs_localShapeOf,
    omissionRuns_sum_eq_tallyRuns rows hadm]

theorem length_eq_fulls_add_nonfullRows (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x) :
    rows.length =
      (modelTally rows).fulls + (localShapeOf rows).nonfullRows := by
  have h := length_eq_tallyRows rows hadm
  simp [tallyRows, localShapeOf, LocalShape.nonfullRows] at h ⊢
  omega

/-! `localShapes u r` is the complete finite set of non-full histograms
with charge at most `u` and at most `r` represented omission runs. -/

def localShapes (u r : Nat) : List LocalShape :=
  Superperm6.cTable.flatMap fun q =>
    markShapes.flatMap fun p =>
      (List.range (u + 1)).filterMap fun J =>
        let s : LocalShape :=
          ⟨q.1, q.2.1, J, p.single1, p.single2, p.single3, p.double⟩
        if s.charge ≤ u ∧ s.runs ≤ r then some s else none

theorem mark_localShapeOf_mem (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x)
    (hruns : (localShapeOf rows).runs ≤ 3) :
    (localShapeOf rows).mark ∈ markShapes := by
  change
    (modelTally rows).single1 + (modelTally rows).single2 +
      (modelTally rows).single3 + 2 * (modelTally rows).double ≤ 3 at hruns
  simp only [localShapeOf, LocalShape.mark, markShapes,
    List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨(modelTally rows).single1, by omega,
    (modelTally rows).single2, by omega,
    (modelTally rows).single3, by omega,
    (modelTally rows).double, by omega, ?_⟩
  simp [MarkShape.runs]
  omega

theorem localShapeOf_mem_localShapes (rows : List MarkedRow)
    (hmodel : ModelTrail rows) {u r : Nat}
    (hcharge : (localShapeOf rows).charge ≤ u)
    (hruns : (localShapeOf rows).runs ≤ r)
    (hu : u ≤ 20) (hr3 : r ≤ 3) :
    localShapeOf rows ∈ localShapes u r := by
  let t := modelTally rows
  have hbounds := modelTally_reset_weight_bounds rows hmodel.1
  have hweight : t.weight ≤ 20 := by
    have : t.weight ≤ (localShapeOf rows).charge := by
      dsimp [t, localShapeOf, LocalShape.charge, LocalShape.mark,
        MarkShape.charge]
      omega
    omega
  obtain ⟨cap, hcap⟩ := cTable_covers_feasible
    (X := t.resets) (H := t.weight) hweight hbounds.1 hbounds.2
  have hmark := mark_localShapeOf_mem rows hmodel.1 (by omega)
  unfold localShapes
  apply List.mem_flatMap.mpr
  refine ⟨(t.resets, t.weight, cap), hcap, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨(localShapeOf rows).mark, hmark, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨t.loops, ?_, ?_⟩
  · simp only [List.mem_range]
    have : t.loops ≤ (localShapeOf rows).charge := by
      dsimp [t, localShapeOf, LocalShape.charge, LocalShape.mark,
        MarkShape.charge]
      omega
    omega
  · change
      (if (localShapeOf rows).charge ≤ u ∧
          (localShapeOf rows).runs ≤ r then
        some (localShapeOf rows)
      else none) = some (localShapeOf rows)
    rw [if_pos ⟨hcharge, hruns⟩]

/-! ## Certified local caps -/

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem le_listMax_of_mem {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    x ≤ listMax xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [listMax]
      · exact (ih hx).trans (Nat.le_max_right _ _)

def phiMatches (s : LocalShape) (q : Nat × Nat × Nat × Nat) : Prop :=
  q.1 = s.mark.charge ∧ q.2.1 = s.weight ∧ q.2.2.1 = s.resets

instance (s : LocalShape) (q : Nat × Nat × Nat × Nat) :
    Decidable (phiMatches s q) := by
  unfold phiMatches
  infer_instance

def phiLocalCap (s : LocalShape) : Nat :=
  listMax (phiTable.filterMap fun q =>
    if phiMatches s q then
      some (q.2.2.2 + s.resets + 1 + s.loops)
    else none)

theorem phi_entry_le_localCap {s : LocalShape}
    {q : Nat × Nat × Nat × Nat} (hq : q ∈ phiTable)
    (hmatch : phiMatches s q) :
    q.2.2.2 + s.resets + 1 + s.loops ≤ phiLocalCap s := by
  apply le_listMax_of_mem
  apply List.mem_filterMap.mpr
  exact ⟨q, hq, by simp [hmatch]⟩

def twoMatches (s : LocalShape) (q : TwoQuery) : Prop :=
  q.pattern.single1 = s.single1 ∧
  q.pattern.single2 = s.single2 ∧
  q.pattern.single3 = s.single3 ∧
  q.pattern.double = s.double ∧
  q.resets = s.resets ∧ q.weight = s.weight ∧ q.loops = s.loops

instance (s : LocalShape) (q : TwoQuery) :
    Decidable (twoMatches s q) := by
  unfold twoMatches
  infer_instance

def twoLocalCap (s : LocalShape) : Nat :=
  listMax (twoQueries.filterMap fun q =>
    if twoMatches s q then some q.cap else none)

theorem two_entry_le_localCap {s : LocalShape} {q : TwoQuery}
    (hq : q ∈ twoQueries) (hmatch : twoMatches s q) :
    q.cap ≤ twoLocalCap s := by
  apply le_listMax_of_mem
  apply List.mem_filterMap.mpr
  exact ⟨q, hq, by simp [hmatch]⟩

def localCap (s : LocalShape) : Nat :=
  if s.runs = 0 then B s.charge
  else if s.runs = 1 then phiLocalCap s
  else if s.runs = 2 then twoLocalCap s
  else if s.runs = 3 then B s.charge
  else 0

/-! The two-run table is complete for every histogram which can occur in
the `m = 2`, `b = 2` slice. -/

def twoCovered (s : LocalShape) : Bool :=
  twoQueries.any fun q => decide (twoMatches s q)

theorem twoShapes_covered :
    ((localShapes 10 2).filter fun s => s.runs = 2).all twoCovered = true := by
  native_decide

theorem exists_twoQuery_of_shape {s : LocalShape}
    (hs : s ∈ localShapes 10 2) (hr : s.runs = 2) :
    ∃ q ∈ twoQueries, twoMatches s q := by
  have hs' :
      s ∈ (localShapes 10 2).filter fun s => s.runs = 2 := by
    exact List.mem_filter.mpr ⟨hs, by simpa [hr]⟩
  have hc := (List.all_eq_true.mp twoShapes_covered) s hs'
  simp only [twoCovered, List.any_eq_true, decide_eq_true_eq] at hc
  exact hc

/-! Three represented runs occur only for `m = 1`, hence with charge at
most five.  These few exact histograms are checked directly against the
phase-complete search. -/

def tripleBudget (s : LocalShape) : Budget :=
  { fullNeed := B s.charge + 1 - s.nonfullRows
    resets := s.resets
    weight := s.weight
    loops := s.loops
    single1 := s.single1
    single2 := s.single2
    single3 := s.single3
    double := s.double }

def tripleShapes : List LocalShape :=
  (localShapes 5 3).filter fun s => s.runs = 3

theorem tripleShapes_checked :
    tripleShapes.all (fun s => phaseSearch 30 (tripleBudget s) == false) =
      true := by
  native_decide

theorem tripleShape_search_empty {s : LocalShape} (hs : s ∈ tripleShapes) :
    phaseSearch 30 (tripleBudget s) = false := by
  have h := (List.all_eq_true.mp tripleShapes_checked) s hs
  simpa using h

theorem three_run_trail_le_B (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hruns : (localShapeOf rows).runs = 3)
    (hcharge : (localShapeOf rows).charge ≤ 5) :
    rows.length ≤ B (localShapeOf rows).charge := by
  let s := localShapeOf rows
  have hsLocal : s ∈ localShapes 5 3 :=
    localShapeOf_mem_localShapes rows hmodel hcharge (by omega)
      (by omega) (by omega)
  have hs : s ∈ tripleShapes :=
    List.mem_filter.mpr ⟨hsLocal, by simpa [s, hruns]⟩
  have hempty := tripleShape_search_empty hs
  by_contra hcap
  have hlenEq := length_eq_fulls_add_nonfullRows rows hmodel.1
  have hfull :
      B s.charge + 1 - s.nonfullRows ≤ (modelTally rows).fulls := by
    dsimp [s] at hcap hlenEq ⊢
    omega
  have hmatch : ModelMatches (tripleBudget s) rows := by
    unfold ModelMatches
    dsimp [tripleBudget, s, localShapeOf]
    exact ⟨hfull, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hcharge20 :
      (rows.map MarkedRow.charge).sum ≤ 20 := by
    rw [← LocalShape.charge_localShapeOf_eq rows hmodel.1]
    exact hcharge.trans (by omega)
  have hlen30 :=
    markedTrail_length_le_30 rows hmodel.1 hmodel.2.2 hcharge20
  exact no_trail_of_phase_mirror_empty 30 (tripleBudget s) hempty
    rows hmodel hmatch hlen30

theorem modelTrail_length_le_localCap (rows : List MarkedRow)
    (hmodel : ModelTrail rows)
    (hruns3 : (localShapeOf rows).runs ≤ 3)
    (hcharge20 : (localShapeOf rows).charge ≤ 20)
    (hone : 1 ≤ (localShapeOf rows).runs →
      (localShapeOf rows).charge ≤ 15)
    (htwo : 2 ≤ (localShapeOf rows).runs →
      (localShapeOf rows).charge ≤ 10)
    (hthree : 3 ≤ (localShapeOf rows).runs →
      (localShapeOf rows).charge ≤ 5) :
    rows.length ≤ localCap (localShapeOf rows) := by
  let t := modelTally rows
  let s := localShapeOf rows
  have hbounds := modelTally_reset_weight_bounds rows hmodel.1
  have hlenEq := length_eq_fulls_add_nonfullRows rows hmodel.1
  have hsRuns : s.runs ≤ 3 := by simpa [s] using hruns3
  rcases Nat.eq_zero_or_pos s.runs with hr0 | hrpos
  · have hmarks :
        t.single1 = 0 ∧ t.single2 = 0 ∧ t.single3 = 0 ∧ t.double = 0 := by
      change
        t.single1 + t.single2 + t.single3 + 2 * t.double = 0 at hr0
      omega
    rcases hmarks with ⟨hs1, hs2, hs3, hd⟩
    have hcap := trail_rows_le_B (rows := rows)
      (X := t.resets) (H := t.weight) (J := t.loops)
      (v := s.charge) hmodel
      (by
        dsimp only
        exact ⟨rfl, rfl, rfl, hs1, hs2, hs3, hd⟩)
      (by
        change t.weight + t.loops = s.charge
        dsimp [s, localShapeOf, LocalShape.charge, LocalShape.mark,
          MarkShape.charge, t]
        rw [hs1, hs2, hs3, hd]
        omega)
      hcharge20
    simpa [localCap, hr0, s] using hcap
  · by_cases hr1 : s.runs = 1
    · have hmark :
          t.double = 0 ∧
          1 ≤ s.mark.charge ∧ s.mark.charge ≤ 3 ∧
          t.single1 = (if s.mark.charge = 1 then 1 else 0) ∧
          t.single2 = (if s.mark.charge = 2 then 1 else 0) ∧
          t.single3 = (if s.mark.charge = 3 then 1 else 0) := by
        have hrun :
            t.single1 + t.single2 + t.single3 + 2 * t.double = 1 := by
          simpa [s, localShapeOf, LocalShape.runs, LocalShape.mark,
            MarkShape.runs, t] using hr1
        have hcases :
            (t.single1 = 1 ∧ t.single2 = 0 ∧ t.single3 = 0 ∧
              t.double = 0) ∨
            (t.single1 = 0 ∧ t.single2 = 1 ∧ t.single3 = 0 ∧
              t.double = 0) ∨
            (t.single1 = 0 ∧ t.single2 = 0 ∧ t.single3 = 1 ∧
              t.double = 0) := by
          omega
        rcases hcases with h | h | h
        · rcases h with ⟨hs1, hs2, hs3, hd⟩
          simp [s, localShapeOf, LocalShape.mark, MarkShape.charge, t,
            hs1, hs2, hs3, hd]
        · rcases h with ⟨hs1, hs2, hs3, hd⟩
          simp [s, localShapeOf, LocalShape.mark, MarkShape.charge, t,
            hs1, hs2, hs3, hd]
        · rcases h with ⟨hs1, hs2, hs3, hd⟩
          simp [s, localShapeOf, LocalShape.mark, MarkShape.charge, t,
            hs1, hs2, hs3, hd]
      have htotal : s.mark.charge + t.weight ≤ 15 := by
        have hcharge := hone (by simpa [s, hr1])
        dsimp [s, localShapeOf, LocalShape.charge, LocalShape.mark,
          MarkShape.charge, t] at hcharge ⊢
        omega
      obtain ⟨cap, hcapmem⟩ := phiTable_covers
        (c := s.mark.charge) (w := t.weight) (x := t.resets)
        ⟨hmark.2.1, hmark.2.2.1⟩ hbounds htotal
      have hprofile : SingleProfile rows s.mark.charge t.resets
          t.weight t.loops := by
        rcases hmark with ⟨hd, hc1, hc3, hs1, hs2, hs3⟩
        unfold SingleProfile
        exact ⟨rfl, rfl, rfl, hs1, hs2, hs3, hd⟩
      let core := eraseLoops rows
      have hcore := modelTrail_eraseLoops rows hmodel
      have htally := modelTally_eraseLoops rows hmodel.1
      have hcoreProfile :
          SingleProfile core s.mark.charge t.resets t.weight 0 := by
        rcases hprofile with ⟨hx, hw, _hl, hs1, hs2, hs3, hd⟩
        simp [SingleProfile, core, htally, t, hx, hw, hs1, hs2, hs3, hd]
      have hfull := phi_cap hcapmem core hcore hcoreProfile
      have hfullEq : (modelTally core).fulls = t.fulls := by
        simpa [core, t] using congrArg Tally.fulls htally
      have hentry :
          cap + s.resets + 1 + s.loops ≤ phiLocalCap s := by
        apply phi_entry_le_localCap hcapmem
        exact ⟨rfl, rfl, rfl⟩
      have hrunRows :
          t.single1 + t.single2 + t.single3 + t.double = 1 := by
        have :
            t.single1 + t.single2 + t.single3 + 2 * t.double = 1 := by
          simpa [s, localShapeOf, LocalShape.runs, LocalShape.mark,
            MarkShape.runs, t] using hr1
        omega
      have hrows :
          rows.length = t.fulls + s.resets + 1 + s.loops := by
        have hnonfull :
            s.nonfullRows = t.resets + t.loops + 1 := by
          dsimp [s, localShapeOf, LocalShape.nonfullRows, t]
          dsimp [t] at hrunRows
          omega
        rw [hlenEq, hnonfull]
        dsimp [s, localShapeOf, t]
        omega
      have : rows.length ≤ phiLocalCap s := by omega
      simpa [localCap, hr1, hrpos.ne', s] using this
    · by_cases hr2 : s.runs = 2
      · have hsLocal : s ∈ localShapes 10 2 :=
          localShapeOf_mem_localShapes rows hmodel
            (htwo (by simpa [s, hr2])) (by simpa [s, hr2])
            (by omega) (by omega)
        obtain ⟨q, hq, hqmatch⟩ :=
          exists_twoQuery_of_shape hsLocal hr2
        have hprofile :
            PatternProfile rows q.pattern q.resets q.weight q.loops := by
          rcases hqmatch with
            ⟨hs1, hs2, hs3, hd, hx, hw, hl⟩
          unfold PatternProfile
          exact ⟨by simpa [s, localShapeOf, t] using hx.symm,
            by simpa [s, localShapeOf, t] using hw.symm,
            by simpa [s, localShapeOf, t] using hl.symm,
            by simpa [s, localShapeOf, t] using hs1.symm,
            by simpa [s, localShapeOf, t] using hs2.symm,
            by simpa [s, localShapeOf, t] using hs3.symm,
            by simpa [s, localShapeOf, t] using hd.symm⟩
        have hqcap := two_mark_cap hq rows hmodel hprofile
        have hentry := two_entry_le_localCap hq hqmatch
        have : rows.length ≤ twoLocalCap s := hqcap.trans hentry
        simpa [localCap, hr1, hr2, hrpos.ne', s] using this
      · have hr3 : s.runs = 3 := by omega
        have hcap := three_run_trail_le_B rows hmodel hr3
          (hthree (by simpa [s, hr3]))
        simpa [localCap, hr1, hr2, hr3, hrpos.ne', s] using hcap

/-! ## Dynamic-programming composition -/

def exactLocalShapes (v r : Nat) : List LocalShape :=
  Superperm6.cTable.flatMap fun q =>
    markShapes.filterMap fun p =>
      if p.runs = r ∧ q.2.1 + p.charge ≤ v then
        some
          ⟨q.1, q.2.1, v - q.2.1 - p.charge,
            p.single1, p.single2, p.single3, p.double⟩
      else none

def localMax (v r : Nat) : Nat :=
  listMax ((exactLocalShapes v r).map localCap)

theorem localShapeOf_mem_exactLocalShapes (rows : List MarkedRow)
    (hmodel : ModelTrail rows) {v r : Nat}
    (hv : (localShapeOf rows).charge = v)
    (hr : (localShapeOf rows).runs = r)
    (hv20 : v ≤ 20) (hr3 : r ≤ 3) :
    localShapeOf rows ∈ exactLocalShapes v r := by
  let t := modelTally rows
  have hbounds := modelTally_reset_weight_bounds rows hmodel.1
  have hweight : t.weight ≤ 20 := by
    have : t.weight ≤ (localShapeOf rows).charge := by
      dsimp [t, localShapeOf, LocalShape.charge, LocalShape.mark,
        MarkShape.charge]
      omega
    omega
  obtain ⟨cap, hcap⟩ := cTable_covers_feasible
    (X := t.resets) (H := t.weight) hweight hbounds.1 hbounds.2
  have hmark := mark_localShapeOf_mem rows hmodel.1 (by
    rw [hr]
    exact hr3)
  unfold exactLocalShapes
  apply List.mem_flatMap.mpr
  refine ⟨(t.resets, t.weight, cap), hcap, ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨(localShapeOf rows).mark, hmark, ?_⟩
  have hcondition :
      (localShapeOf rows).mark.runs = r ∧
        t.weight + (localShapeOf rows).mark.charge ≤ v := by
    constructor
    · simpa [LocalShape.runs] using hr
    · dsimp [localShapeOf, LocalShape.charge, LocalShape.mark,
        MarkShape.charge, t] at hv ⊢
      omega
  rw [if_pos hcondition]
  dsimp [localShapeOf, LocalShape.mark, t]
  congr 2
  all_goals
    dsimp [localShapeOf, LocalShape.mark, LocalShape.charge,
      MarkShape.charge, t] at hv ⊢
    omega

theorem localCap_le_localMax {s : LocalShape} {v r : Nat}
    (hs : s ∈ exactLocalShapes v r) :
    localCap s ≤ localMax v r := by
  apply le_listMax_of_mem
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

def systemScore : Nat → Nat → Nat → Nat
  | 0, _, r => if r = 0 then 1 else 0
  | tau + 1, u, r =>
      listMax ((List.range (u + 1)).flatMap fun v =>
        (List.range (r + 1)).map fun q =>
          let tail := systemScore tau (u - v) (r - q)
          if tail = 0 then 0 else localMax v q + tail)

def systemCandidate (tau u r v q : Nat) : Nat :=
  let tail := systemScore tau (u - v) (r - q)
  if tail = 0 then 0 else localMax v q + tail

def systemCap (tau u r : Nat) : Nat :=
  systemScore tau u r - 1

@[simp] theorem systemScore_zero (u r : Nat) :
    systemScore 0 u r = if r = 0 then 1 else 0 := rfl

@[simp] theorem systemScore_succ (tau u r : Nat) :
    systemScore (tau + 1) u r =
      listMax ((List.range (u + 1)).flatMap fun v =>
        (List.range (r + 1)).map fun q =>
          systemCandidate tau u r v q) := rfl

theorem local_add_score_le_systemScore {tau u r v q : Nat}
    (hv : v ≤ u) (hq : q ≤ r)
    (htail : 0 < systemScore tau (u - v) (r - q)) :
    localMax v q + systemScore tau (u - v) (r - q) ≤
      systemScore (tau + 1) u r := by
  rw [systemScore_succ]
  apply le_listMax_of_mem
  apply List.mem_flatMap.mpr
  refine ⟨v, by simp; omega, ?_⟩
  apply List.mem_map.mpr
  refine ⟨q, by simp; omega, ?_⟩
  simp [systemCandidate, htail.ne']

theorem systemScore_pos_zero_runs :
  ∀ tau u, 0 < systemScore tau u 0
  | 0, u => by simp
  | tau + 1, u => by
      have htail := systemScore_pos_zero_runs tau u
      have hle := local_add_score_le_systemScore
        (tau := tau) (u := u) (r := 0) (v := 0) (q := 0)
        (by omega) (by omega) (by simpa using htail)
      have hle' :
          localMax 0 0 + systemScore tau u 0 ≤
            systemScore (tau + 1) u 0 := by
        simpa using hle
      omega

def CapacityRegime (u r : Nat) : Prop :=
  u ≤ 20 ∧ r ≤ 3 ∧
    (1 ≤ r → u ≤ 15) ∧
    (2 ≤ r → u ≤ 10) ∧
    (3 ≤ r → u ≤ 5)

instance (u r : Nat) : Decidable (CapacityRegime u r) := by
  unfold CapacityRegime
  infer_instance

def trailsCharge (trails : List (List MarkedRow)) : Nat :=
  (trails.flatten.map MarkedRow.charge).sum

def trailsRuns (trails : List (List MarkedRow)) : Nat :=
  (trails.flatten.map MarkedRow.omissionRuns).sum

@[simp] theorem trailsCharge_nil : trailsCharge [] = 0 := rfl
@[simp] theorem trailsRuns_nil : trailsRuns [] = 0 := rfl

@[simp] theorem trailsCharge_cons (rows : List MarkedRow)
    (trails : List (List MarkedRow)) :
    trailsCharge (rows :: trails) =
      (rows.map MarkedRow.charge).sum + trailsCharge trails := by
  simp [trailsCharge, List.sum_append]

@[simp] theorem trailsRuns_cons (rows : List MarkedRow)
    (trails : List (List MarkedRow)) :
    trailsRuns (rows :: trails) =
      (rows.map MarkedRow.omissionRuns).sum + trailsRuns trails := by
  simp [trailsRuns, List.sum_append]

theorem trails_length_succ_le_systemScore :
    ∀ (trails : List (List MarkedRow)) (tau u r : Nat),
      trails.length ≤ tau →
      (∀ rows ∈ trails, ModelTrail rows) →
      trailsCharge trails ≤ u →
      trailsRuns trails = r →
      CapacityRegime u r →
      trails.flatten.length + 1 ≤ systemScore tau u r
  | [], tau, u, r, _htau, _hmodel, _hcharge, hruns, _hregime => by
      simp at hruns
      subst r
      simpa using systemScore_pos_zero_runs tau u
  | rows :: trails, 0, u, r, htau, _hmodel, _hcharge, _hruns,
      _hregime => by
      simp at htau
  | rows :: trails, tau + 1, u, r, htau, hmodel, hcharge, hruns,
      hregime => by
      have hrowsModel := hmodel rows (by simp)
      have htailModel :
          ∀ t ∈ trails, ModelTrail t :=
        fun t ht => hmodel t (by simp [ht])
      let v := (rows.map MarkedRow.charge).sum
      let q := (rows.map MarkedRow.omissionRuns).sum
      have hvShape : (localShapeOf rows).charge = v :=
        LocalShape.charge_localShapeOf_eq rows hrowsModel.1
      have hqShape : (localShapeOf rows).runs = q :=
        LocalShape.runs_localShapeOf_eq rows hrowsModel.1
      have hchargeSplit : v + trailsCharge trails ≤ u := by
        simpa [v] using hcharge
      have hrunsSplit : q + trailsRuns trails = r := by
        simpa [q] using hruns
      have hv : v ≤ u := by omega
      have hq : q ≤ r := by omega
      rcases hregime with ⟨hu20, hr3, hr15, hr10, hr5⟩
      have hlocalRegime :
          (localShapeOf rows).runs ≤ 3 ∧
          (localShapeOf rows).charge ≤ 20 ∧
          (1 ≤ (localShapeOf rows).runs →
            (localShapeOf rows).charge ≤ 15) ∧
          (2 ≤ (localShapeOf rows).runs →
            (localShapeOf rows).charge ≤ 10) ∧
          (3 ≤ (localShapeOf rows).runs →
            (localShapeOf rows).charge ≤ 5) := by
        rw [hvShape, hqShape]
        interval_cases r <;> simp_all <;> omega
      have hrowsCap := modelTrail_length_le_localCap rows hrowsModel
        hlocalRegime.1 hlocalRegime.2.1 hlocalRegime.2.2.1
        hlocalRegime.2.2.2.1 hlocalRegime.2.2.2.2
      have hs : localShapeOf rows ∈ exactLocalShapes v q :=
        localShapeOf_mem_exactLocalShapes rows hrowsModel
          hvShape hqShape (by omega) (by omega)
      have hlocalMax :
          localCap (localShapeOf rows) ≤ localMax v q :=
        localCap_le_localMax hs
      have htailRegime : CapacityRegime (u - v) (r - q) := by
        unfold CapacityRegime
        interval_cases r <;> simp_all <;> omega
      have htailCharge : trailsCharge trails ≤ u - v := by omega
      have htailRuns : trailsRuns trails = r - q := by omega
      have htailLength := trails_length_succ_le_systemScore trails tau
        (u - v) (r - q) (by simpa using htau) htailModel
        htailCharge htailRuns htailRegime
      have htailPos :
          0 < systemScore tau (u - v) (r - q) := by omega
      have hcandidate := local_add_score_le_systemScore
        (tau := tau) hv hq htailPos
      simp only [List.flatten_cons, List.length_append]
      have :
          rows.length + trails.flatten.length + 1 ≤
            localMax v q + systemScore tau (u - v) (r - q) := by
        omega
      exact this.trans hcandidate

theorem trails_length_le_systemCap
    (trails : List (List MarkedRow)) (tau u r : Nat)
    (htau : trails.length ≤ tau)
    (hmodel : ∀ rows ∈ trails, ModelTrail rows)
    (hcharge : trailsCharge trails ≤ u)
    (hruns : trailsRuns trails = r)
    (hregime : CapacityRegime u r) :
    trails.flatten.length ≤ systemCap tau u r := by
  have h := trails_length_succ_le_systemScore trails tau u r
    htau hmodel hcharge hruns hregime
  unfold systemCap
  omega

/-! ## From coarsened instances to the numeric convolution -/

theorem coarsenedModelTrail {k tau u b : Nat}
    (inst : CoarsenedInstance k tau u b) {rows : List MarkedRow}
    (hrows : rows ∈ inst.trails) : ModelTrail rows := by
  refine ⟨?_, inst.compat rows hrows,
    (List.pairwise_flatten.mp inst.disjoint).1 rows hrows⟩
  intro x hx
  have hxFlat : x ∈ inst.trails.flatten :=
    List.mem_flatten.mpr ⟨rows, hrows, hx⟩
  by_cases hempty : x.omitted = ∅
  · exact Or.inl hempty
  · have hnonempty : x.omitted.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hempty
    exact Or.inr ⟨inst.interior x hxFlat, hnonempty,
      MarkedRow.two_runs_unique_pattern x (inst.interior x hxFlat)
        hnonempty⟩

theorem coarsened_row_count_le_systemCap {k tau u b : Nat}
    (inst : CoarsenedInstance k tau u b)
    (hregime : CapacityRegime u
      (inst.trails.flatten.map MarkedRow.omissionRuns).sum) :
    k ≤ systemCap tau u
      (inst.trails.flatten.map MarkedRow.omissionRuns).sum := by
  calc
    k = inst.trails.flatten.length := inst.row_count.symm
    _ ≤ systemCap tau u
        (inst.trails.flatten.map MarkedRow.omissionRuns).sum := by
      apply trails_length_le_systemCap inst.trails tau u
        (inst.trails.flatten.map MarkedRow.omissionRuns).sum
      · exact inst.trail_count
      · exact fun rows hrows => coarsenedModelTrail inst hrows
      · exact inst.charge_le
      · rfl
      · exact hregime

/-! ## Audited registry-level arithmetic -/

def candidateK (c : RegistryCandidate) : Nat :=
  24 + c.family.m.val - c.r.val + c.family.a.val

def candidateTau (c : RegistryCandidate) : Nat :=
  c.family.eta.val + 1 + c.family.b.val

def candidateU (c : RegistryCandidate) : Nat :=
  5 * c.family.m.val - c.r.val

def registryCandidateList : List RegistryCandidate :=
  publishedFamilies.flatMap fun f =>
    List.ofFn fun r : Fin 21 => ⟨f, r⟩

theorem valid_candidate_mem_registryCandidateList {c : RegistryCandidate}
    (hc : c.valid) : c ∈ registryCandidateList := by
  have hfValid : c.family ∈ validFamilies :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1⟩
  have hfFinset : c.family ∈ publishedFamilies.toFinset := by
    rw [← validFamilies_eq_published]
    exact hfValid
  have hf : c.family ∈ publishedFamilies := by
    simpa using hfFinset
  unfold registryCandidateList
  apply List.mem_flatMap.mpr
  exact ⟨c.family, hf, List.mem_ofFn.mpr ⟨c.r, rfl⟩⟩

def markedCapacityOK (c : RegistryCandidate) : Bool :=
  (List.range (c.family.b.val + 1)).all fun runs =>
    if 0 < runs then
      systemCap (candidateTau c) (candidateU c) runs < candidateK c
    else true

def offBlockCapacityOK (c : RegistryCandidate) : Bool :=
  (List.range (c.family.b.val + 1)).all fun runs =>
    systemCap (candidateTau c) (candidateU c - 1) runs < candidateK c

def SharpForestCaseProp (c : RegistryCandidate) : Prop :=
  (c.family.m.val = 2 ∧ c.family.a.val = 0 ∧ c.r.val ≤ 2) ∨
  (c.family.m.val = 3 ∧ c.family.a.val = 0 ∧ c.r.val ≤ 7) ∨
  (c.family.m.val = 4 ∧ c.family.a.val = 0 ∧ c.r.val ≤ 6)

instance (c : RegistryCandidate) : Decidable (SharpForestCaseProp c) := by
  unfold SharpForestCaseProp
  infer_instance

def sharpForestCase (c : RegistryCandidate) : Bool :=
  decide (SharpForestCaseProp c)

def forestCapacityOK (c : RegistryCandidate) : Bool :=
  systemCap (candidateTau c) (candidateU c) 0 < candidateK c ||
    sharpForestCase c

def markedRegistryCheck (c : RegistryCandidate) : Bool :=
  if c.valid ∧ 0 < c.family.m.val then markedCapacityOK c else true

def offBlockRegistryCheck (c : RegistryCandidate) : Bool :=
  if c.valid ∧ 0 < c.family.m.val ∧ 0 < c.family.b.val then
    offBlockCapacityOK c
  else true

def forestRegistryCheck (c : RegistryCandidate) : Bool :=
  if c.valid ∧ 0 < c.family.m.val then forestCapacityOK c else true

theorem marked_registry_checked :
    registryCandidateList.all markedRegistryCheck = true := by
  native_decide

theorem offBlock_registry_checked :
    registryCandidateList.all offBlockRegistryCheck = true := by
  native_decide

theorem forest_registry_checked :
    registryCandidateList.all forestRegistryCheck = true := by
  native_decide

/-! These equalities expose the two audited one-defect interfaces verbatim. -/

theorem m2_b1_capacity_maxima :
    (List.range 10).map (fun r => systemCap 3 (10 - r) 1) =
      [25,24,22,21,19,18,16,15,13,12] := by
  native_decide

theorem m3_b1_capacity_maxima :
    (List.range 15).map (fun r => systemCap 2 (15 - r) 1) =
      [26,25,24,23,22,21,20,18,17,15,14,12,11,9,8] := by
  native_decide

theorem m1_C4_capacity :
    (List.range 6).map (fun u => systemCap 4 u 0) =
      (List.range 6).map C4 := by
  native_decide

theorem candidate_capacity_regime {c : RegistryCandidate}
    (hc : c.valid) (hm : 0 < c.family.m.val) {runs : Nat}
    (hruns : runs ≤ c.family.b.val) :
    CapacityRegime (candidateU c) runs := by
  rcases hc.1 with ⟨hD, _hgenus, _hfaces, _ha⟩
  unfold CapacityRegime candidateU
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  · omega

theorem marked_capacity_strict {c : RegistryCandidate}
    (hc : c.valid) (hm : 0 < c.family.m.val) {runs : Nat}
    (hrunsPos : 0 < runs) (hruns : runs ≤ c.family.b.val) :
    systemCap (candidateTau c) (candidateU c) runs < candidateK c := by
  have hmem := valid_candidate_mem_registryCandidateList hc
  have hall := (List.all_eq_true.mp marked_registry_checked) c hmem
  have hok : markedCapacityOK c = true := by
    simpa [markedRegistryCheck, hc, hm] using hall
  have hrange : runs ∈ List.range (c.family.b.val + 1) := by
    simp
    omega
  have hrun := (List.all_eq_true.mp hok) runs hrange
  simpa [markedCapacityOK, hrunsPos] using hrun

theorem offBlock_capacity_strict {c : RegistryCandidate}
    (hc : c.valid) (hm : 0 < c.family.m.val)
    (hb : 0 < c.family.b.val) {runs : Nat}
    (hruns : runs ≤ c.family.b.val) :
    systemCap (candidateTau c) (candidateU c - 1) runs < candidateK c := by
  have hmem := valid_candidate_mem_registryCandidateList hc
  have hall := (List.all_eq_true.mp offBlock_registry_checked) c hmem
  have hok : offBlockCapacityOK c = true := by
    simpa [offBlockRegistryCheck, hc, hm, hb] using hall
  have hrange : runs ∈ List.range (c.family.b.val + 1) := by
    simp
    omega
  exact of_decide_eq_true ((List.all_eq_true.mp hok) runs hrange)

theorem forest_capacity_or_sharp {c : RegistryCandidate}
    (hc : c.valid) (hm : 0 < c.family.m.val) :
    systemCap (candidateTau c) (candidateU c) 0 < candidateK c ∨
      sharpForestCase c = true := by
  have hmem := valid_candidate_mem_registryCandidateList hc
  have hall := (List.all_eq_true.mp forest_registry_checked) c hmem
  have hok : forestCapacityOK c = true := by
    simpa [forestRegistryCheck, hc, hm] using hall
  simpa [forestCapacityOK] using hok

/-! ## The three bridge alternatives -/

theorem no_marked_bridge_instance {c : RegistryCandidate}
    (hc : c.valid) (hm : 0 < c.family.m.val)
    (inst : CoarsenedInstance (candidateK c) (candidateTau c)
      (candidateU c) c.family.b.val)
    (hrunsPos :
      1 ≤ (inst.trails.flatten.map MarkedRow.omissionRuns).sum) : False := by
  let runs := (inst.trails.flatten.map MarkedRow.omissionRuns).sum
  have hruns := inst.runs_le
  have hregime := candidate_capacity_regime hc hm (runs := runs) hruns
  have hbound := coarsened_row_count_le_systemCap inst hregime
  have hstrict := marked_capacity_strict hc hm
    (runs := runs) hrunsPos hruns
  dsimp [runs] at hbound hstrict
  omega

theorem no_offBlock_bridge_instance {c : RegistryCandidate}
    (hc : c.valid) (hm : 0 < c.family.m.val)
    (hb : 0 < c.family.b.val)
    (inst : CoarsenedInstance (candidateK c) (candidateTau c)
      (candidateU c - 1) c.family.b.val) : False := by
  let runs := (inst.trails.flatten.map MarkedRow.omissionRuns).sum
  have hruns := inst.runs_le
  have hbase := candidate_capacity_regime hc hm (runs := runs) hruns
  have hregime : CapacityRegime (candidateU c - 1) runs := by
    unfold CapacityRegime at hbase ⊢
    omega
  have hbound := coarsened_row_count_le_systemCap inst hregime
  have hstrict := offBlock_capacity_strict hc hm hb
    (runs := runs) hruns
  dsimp [runs] at hbound hstrict
  omega

theorem no_forest_bridge_instance {c : RegistryCandidate}
    (hc : c.valid) (hm : 0 < c.family.m.val)
    (inst : ForestInstance (candidateK c) (candidateTau c)
      (candidateU c) (c.r.val - c.family.a.val)) : False := by
  rcases forest_capacity_or_sharp hc hm with hstrict | hsharp
  · have hruns :
        (inst.trails.flatten.map MarkedRow.omissionRuns).sum = 0 :=
      sum_omissionRuns_eq_zero_of_unmarked inst.unmarked
    have hregime : CapacityRegime (candidateU c) 0 :=
      candidate_capacity_regime hc hm (by omega)
    have hbound := coarsened_row_count_le_systemCap
      inst.toCoarsenedInstance (by
        change CapacityRegime (candidateU c)
          (inst.trails.flatten.map MarkedRow.omissionRuns).sum
        rw [hruns]
        exact hregime)
    change candidateK c ≤ systemCap (candidateTau c) (candidateU c)
      (inst.trails.flatten.map MarkedRow.omissionRuns).sum at hbound
    rw [hruns] at hbound
    omega
  · have hD := hc.1.1
    change decide (SharpForestCaseProp c) = true at hsharp
    have hsharp' : SharpForestCaseProp c := of_decide_eq_true hsharp
    rcases hsharp' with hm2 | hm3 | hm4
    · rcases hm2 with ⟨hm2, ha0, hr⟩
      have inst' :
          ForestInstance (26 - c.r.val) 3 (10 - c.r.val) c.r.val := by
        convert inst using 1 <;>
          (try simp [candidateK, candidateTau, candidateU]) <;> omega
      exact no_m2_sharp_forest c.r.val (by omega) inst'
    · rcases hm3 with ⟨hm3, ha0, hr⟩
      have inst' :
          ForestInstance (27 - c.r.val) 2 (15 - c.r.val) c.r.val := by
        convert inst using 1 <;>
          (try simp [candidateK, candidateTau, candidateU]) <;> omega
      exact no_m3_sharp_forest c.r.val (by omega) inst'
    · rcases hm4 with ⟨hm4, ha0, hr⟩
      have inst' :
          ForestInstance (28 - c.r.val) 1 (20 - c.r.val) c.r.val := by
        convert inst using 1 <;>
          (try simp [candidateK, candidateTau, candidateU]) <;> omega
      exact no_m4_sharp_forest c.r.val (by omega) inst'

end Superperm6.Section57Closure
