import Section57Closure.CapacityChecks

/-!
# Certified one-trail capacity theorems

The booleans checked in `CapacityChecks` become universal statements here
through `SearchCore.no_trail_of_phase_mirror_empty`.  In particular, every
upper bound below is about the real `MarkedRow` model, not merely the compact
mirror records.
-/

namespace Superperm6.Section57Closure

open Superperm6
open SearchCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-! ## Charge and row accounting -/

def kindCharge : Kind → Nat
  | .full => 0
  | .reset w => w
  | .loop => 1
  | .single c => c
  | .double => 2
  | .invalid => 0

theorem admissible_charge_eq_kindCharge (x : MarkedRow) (hx : Admissible x) :
    x.charge = kindCharge (modelKind x) := by
  rcases x with ⟨⟨p, L⟩, s⟩
  have h := (show
      Admissible (⟨rowOfLength 1 L, s⟩ : MarkedRow) →
        (⟨rowOfLength 1 L, s⟩ : MarkedRow).charge =
          kindCharge (modelKind ⟨rowOfLength 1 L, s⟩) by
      native_decide +revert)
  simpa [Admissible, MarkedRow.OmissionsInterior, MarkedRow.omissionRuns,
    MarkedRow.charge, Row.length, rowOfLength, modelKind, kindCharge] using h hx

def tallyCharge (t : Tally) : Nat :=
  t.weight + t.loops + t.single1 + 2 * t.single2 + 3 * t.single3 +
    2 * t.double

theorem tallyCharge_addKind (t : Tally) {k : Kind} (hk : Supported k) :
    tallyCharge (t.addKind k) = tallyCharge t + kindCharge k := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tallyCharge, Tally.addKind, kindCharge] <;> omega

theorem charge_sum_eq_tally (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x) :
    (rows.map MarkedRow.charge).sum = tallyCharge (modelTally rows) := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
      have hx := admissible_charge_eq_kindCharge x (hadm x (by simp))
      have htail := ih (fun y hy => hadm y (by simp [hy]))
      have hs := admissible_kind_supported x (hadm x (by simp))
      simp only [List.map_cons, List.sum_cons, modelTally]
      rw [tallyCharge_addKind _ hs, hx, htail]
      omega

def tallyRows (t : Tally) : Nat :=
  t.fulls + t.resets + t.loops + t.single1 + t.single2 + t.single3 +
    t.double

theorem tallyRows_addKind (t : Tally) {k : Kind} (hk : Supported k) :
    tallyRows (t.addKind k) = tallyRows t + 1 := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [tallyRows, Tally.addKind] <;> omega

theorem length_eq_tallyRows (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x) :
    rows.length = tallyRows (modelTally rows) := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
      have hx := admissible_kind_supported x (hadm x (by simp))
      simp only [List.length_cons, modelTally]
      rw [tallyRows_addKind _ hx, ih (fun y hy => hadm y (by simp [hy]))]

theorem modelTally_reset_weight_bounds (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x) :
    2 * (modelTally rows).resets ≤ (modelTally rows).weight ∧
      (modelTally rows).weight ≤ 4 * (modelTally rows).resets := by
  have h := mirrorTally_reset_weight_bounds (rows.map encode)
    (supported_map_encode rows hadm)
  simpa [mirrorTally_map_encode rows hadm] using h

/-! ## Removing ordinary loop rows -/

def eraseLoops (rows : List MarkedRow) : List MarkedRow :=
  rows.filter fun x => modelKind x ≠ .loop

theorem eraseLoops_cons (x : MarkedRow) (xs : List MarkedRow) :
    eraseLoops (x :: xs) =
      if modelKind x = .loop then eraseLoops xs else x :: eraseLoops xs := by
  by_cases h : modelKind x = .loop <;> simp [eraseLoops, h]

theorem modelKind_loop_row {x : MarkedRow} (hx : modelKind x = .loop) :
    x.omitted = ∅ ∧ x.row = rowOfLength x.row.start 3 := by
  rcases x with ⟨⟨p, L⟩, s⟩
  simp only [modelKind] at hx
  split at hx
  next hs =>
    split at hx
    next => simp at hx
    next =>
      split at hx
      next hL =>
        refine ⟨hs, ?_⟩
        simp only [rowOfLength]
        congr
        apply Fin.ext
        exact hL
      next => simp at hx
  next =>
    split at hx
    next => simp at hx
    next => split at hx <;> simp_all

theorem chain_erase_model_loops (rows : List MarkedRow)
    (hchain : rows.IsChain MarkedCompatible) :
    (eraseLoops rows).IsChain MarkedCompatible := by
  unfold eraseLoops
  apply isChain_filter_of_bridge (hbridge := ?_) hchain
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

theorem modelTrail_eraseLoops (rows : List MarkedRow)
    (htrail : ModelTrail rows) :
    ModelTrail (eraseLoops rows) := by
  refine ⟨?_, chain_erase_model_loops rows htrail.2.1, ?_⟩
  · intro x hx
    exact htrail.1 x (List.mem_of_mem_filter hx)
  · exact htrail.2.2.filter _

theorem modelTally_eraseLoops (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x) :
    modelTally (eraseLoops rows) = { modelTally rows with loops := 0 } := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
      have hx := admissible_kind_supported x (hadm x (by simp))
      have hit := ih (fun y hy => hadm y (by simp [hy]))
      rw [eraseLoops_cons]
      rcases hx with h | h | h | h | h | h | h | h | h <;>
        simp [h, modelTally, Tally.addKind, hit]

/-! ## Appendix-B capacity entries -/

theorem cQuery_check_of_mem {q : CQuery} (hq : q ∈ cQueries) :
    q.check = true :=
  (List.all_eq_true.mp cQueries_checked) q hq

theorem cTable_weight_le_twenty {X H c : Nat}
    (hmem : (X, H, c) ∈ Superperm6.cTable) : H ≤ 20 := by
  simp [Superperm6.cTable] at hmem
  omega

theorem cTable_entry {X H c : Nat}
    (hmem : (X, H, c) ∈ Superperm6.cTable) :
    (∀ rows : List MarkedRow,
      ModelTrail rows → OrdinaryProfile rows X H →
        (modelTally rows).fulls ≤ c) ∧
    (∃ rows : List MarkedRow,
      ModelTrail rows ∧ OrdinaryProfile rows X H ∧
        (modelTally rows).fulls = c) := by
  let q : CQuery := ⟨X, H, c⟩
  have hq : q ∈ cQueries := by
    simpa [q, cQueries] using hmem
  have hcheck := cQuery_check_of_mem hq
  have hall :
      ((phaseSearch 30 q.upperBudget = false ∧ ModelTrail q.witness) ∧
        OrdinaryProfile q.witness q.X q.H) ∧
          (modelTally q.witness).fulls = q.cap := by
    simpa [CQuery.check] using hcheck
  constructor
  · intro rows htrail hprofile
    by_contra hcap
    have hmatch : ModelMatches q.upperBudget rows := by
      rcases hprofile with ⟨hr, hw, hl, hs1, hs2, hs3, hd⟩
      simp [ModelMatches, CQuery.upperBudget, q, hr, hw, hl, hs1, hs2, hs3, hd]
      omega
    have hcharge : (rows.map MarkedRow.charge).sum ≤ 20 := by
      rw [charge_sum_eq_tally rows htrail.1]
      rcases hprofile with ⟨hr, hw, hl, hs1, hs2, hs3, hd⟩
      simp [tallyCharge, hw, hl, hs1, hs2, hs3, hd]
      exact cTable_weight_le_twenty hmem
    have hlen : rows.length ≤ 30 :=
      markedTrail_length_le_30 rows htrail.1 htrail.2.2 hcharge
    exact no_trail_of_phase_mirror_empty 30 q.upperBudget hall.1.1.1 rows
      htrail hmatch hlen
  · exact ⟨q.witness, hall.1.1.2, hall.1.2, hall.2⟩

theorem cTable_covers_feasible {X H : Nat}
    (hH : H ≤ 20) (hlower : 2 * X ≤ H) (hupper : H ≤ 4 * X) :
    ∃ c, (X, H, c) ∈ Superperm6.cTable := by
  have hX : X ≤ 10 := by omega
  interval_cases X <;> interval_cases H <;>
    simp [Superperm6.cTable]

theorem cTable_row_le_B :
    ∀ q ∈ Superperm6.cTable, ∀ v ∈ List.range 21,
      q.2.1 ≤ v → q.2.2 + q.1 + v - q.2.1 ≤ B v := by
  native_decide

theorem trail_rows_le_B {rows : List MarkedRow} {X H J v : Nat}
    (htrail : ModelTrail rows)
    (hprofile : let t := modelTally rows
      t.resets = X ∧ t.weight = H ∧ t.loops = J ∧
        t.single1 = 0 ∧ t.single2 = 0 ∧ t.single3 = 0 ∧ t.double = 0)
    (hcharge : H + J = v) (hv : v ≤ 20) :
    rows.length ≤ B v := by
  let core := eraseLoops rows
  have hcore := modelTrail_eraseLoops rows htrail
  have htally := modelTally_eraseLoops rows htrail.1
  rcases hprofile with ⟨hr, hw, hl, hs1, hs2, hs3, hd⟩
  have hbounds := modelTally_reset_weight_bounds rows htrail.1
  obtain ⟨c, hc⟩ := cTable_covers_feasible (X := X) (H := H)
    (by omega) (by omega) (by omega)
  have hordinary : OrdinaryProfile core X H := by
    simp [OrdinaryProfile, core, htally, hr, hw, hs1, hs2, hs3, hd]
  have hfull := (cTable_entry hc).1 core hcore hordinary
  have hfullEq : (modelTally core).fulls = (modelTally rows).fulls := by
    simpa [core] using congrArg Tally.fulls htally
  have hlenEq := length_eq_tallyRows rows htrail.1
  have hvMem : v ∈ List.range 21 := by
    simp only [List.mem_range]
    omega
  have hHv : H ≤ v := by omega
  have harith0 := cTable_row_le_B (X, H, c) hc v hvMem hHv
  have harith : c + X + v - H ≤ B v := by
    simpa using harith0
  have hlenEq' :
      rows.length = (modelTally rows).fulls + X + J := by
    simpa [tallyRows, hr, hl, hs1, hs2, hs3, hd] using hlenEq
  omega

/-! ## One strictly-interior marked row -/

def SingleProfile (rows : List MarkedRow) (c x w loops : Nat) : Prop :=
  let t := modelTally rows
  t.resets = x ∧ t.weight = w ∧ t.loops = loops ∧
    t.single1 = (if c = 1 then 1 else 0) ∧
    t.single2 = (if c = 2 then 1 else 0) ∧
    t.single3 = (if c = 3 then 1 else 0) ∧ t.double = 0

instance (rows : List MarkedRow) (c x w loops : Nat) :
    Decidable (SingleProfile rows c x w loops) := by
  unfold SingleProfile
  infer_instance

theorem phiQuery_check_of_mem {q : PhiQuery} (hq : q ∈ phiQueries) :
    q.check = true :=
  (List.all_eq_true.mp phiQueries_checked) q hq

theorem phiTable_charge_le {c w x cap : Nat}
    (hmem : (c, w, x, cap) ∈ phiTable) : c + w ≤ 15 := by
  simp [phiTable] at hmem
  omega

theorem phi_cap {c w x cap : Nat}
    (hmem : (c, w, x, cap) ∈ phiTable) :
    ∀ rows : List MarkedRow, ModelTrail rows →
      SingleProfile rows c x w 0 → (modelTally rows).fulls ≤ cap := by
  let q : PhiQuery := ⟨c, w, x, cap⟩
  have hq : q ∈ phiQueries := by simpa [q, phiQueries] using hmem
  have hcheck := phiQuery_check_of_mem hq
  have hempty : phaseSearch 30 q.upperBudget = false := by
    have hall :
        ((phaseSearch 30 q.upperBudget = false ∧ ModelTrail q.witness) ∧
          ModelMatches q.witnessBudget q.witness) ∧
            (modelTally q.witness).fulls = q.cap := by
      simpa [PhiQuery.check] using hcheck
    exact hall.1.1.1
  intro rows htrail hprofile
  by_contra hcap
  have hmatch : ModelMatches q.upperBudget rows := by
    rcases hprofile with ⟨hr, hw, hl, hs1, hs2, hs3, hd⟩
    simp [ModelMatches, PhiQuery.upperBudget, singleBudget, q,
      hr, hw, hl, hs1, hs2, hs3, hd]
    omega
  have hcharge : (rows.map MarkedRow.charge).sum ≤ 20 := by
    rw [charge_sum_eq_tally rows htrail.1]
    rcases hprofile with ⟨hr, hw, hl, hs1, hs2, hs3, hd⟩
    have htotal := phiTable_charge_le hmem
    have hc : c = 1 ∨ c = 2 ∨ c = 3 := by
      simp [phiTable] at hmem
      omega
    rcases hc with rfl | rfl | rfl <;>
      simp [tallyCharge, hw, hl, hs1, hs2, hs3, hd] <;> omega
  have hlen := markedTrail_length_le_30 rows htrail.1 htrail.2.2 hcharge
  exact no_trail_of_phase_mirror_empty 30 q.upperBudget hempty rows
    htrail hmatch hlen

theorem phiTable_covers {c w x : Nat}
    (hc : 1 ≤ c ∧ c ≤ 3) (hweight : 2 * x ≤ w ∧ w ≤ 4 * x)
    (htotal : c + w ≤ 15) :
    ∃ cap, (c, w, x, cap) ∈ phiTable := by
  rcases hc with ⟨hc1, hc3⟩
  rcases hweight with ⟨hw1, hw2⟩
  have hx : x ≤ 7 := by omega
  have hw : w ≤ 14 := by omega
  interval_cases c <;> interval_cases x <;> interval_cases w <;>
    simp [phiTable] <;> omega

theorem phi_single_arithmetic :
    ∀ q ∈ phiTable, ∀ J ∈ List.range 10, ∀ v ∈ List.range 10,
      v ≤ 9 → q.1 + q.2.1 + J = v →
        q.2.2.2 + q.2.2.1 + 1 + J ≤ B v := by
  native_decide

theorem single_le_B {rows : List MarkedRow} {c x w J v : Nat}
    (htrail : ModelTrail rows) (hprofile : SingleProfile rows c x w J)
    (hc : 1 ≤ c ∧ c ≤ 3) (hcharge : c + w + J = v) (hv : v ≤ 9) :
    rows.length ≤ B v := by
  have hbounds := modelTally_reset_weight_bounds rows htrail.1
  rcases hprofile with ⟨hr, hw, hl, hs1, hs2, hs3, hd⟩
  obtain ⟨cap, hcapmem⟩ := phiTable_covers (c := c) (w := w) (x := x) hc
    (by omega) (by omega)
  let core := eraseLoops rows
  have hcore := modelTrail_eraseLoops rows htrail
  have htally := modelTally_eraseLoops rows htrail.1
  have hcoreProfile : SingleProfile core c x w 0 := by
    simp [SingleProfile, core, htally, hr, hw, hs1, hs2, hs3, hd]
  have hfull := phi_cap hcapmem core hcore hcoreProfile
  have hfullEq : (modelTally core).fulls = (modelTally rows).fulls := by
    simpa [core] using congrArg Tally.fulls htally
  have hlenEq := length_eq_tallyRows rows htrail.1
  have harith := phi_single_arithmetic (c, w, x, cap) hcapmem J
    (by simp; omega) v (by simp; omega) hv hcharge
  have harith' : cap + x + 1 + J ≤ B v := by
    simpa using harith
  rcases hc with ⟨hc1, hc3⟩
  interval_cases c <;>
    simp [tallyRows, hr, hl, hs1, hs2, hs3, hd] at hlenEq <;>
    omega

/-! ## Two marked rows -/

def PatternProfile (rows : List MarkedRow) (p : MarkPattern)
    (X H loops : Nat) : Prop :=
  let t := modelTally rows
  t.resets = X ∧ t.weight = H ∧ t.loops = loops ∧
    t.single1 = p.single1 ∧ t.single2 = p.single2 ∧
    t.single3 = p.single3 ∧ t.double = p.double

instance (rows : List MarkedRow) (p : MarkPattern) (X H loops : Nat) :
    Decidable (PatternProfile rows p X H loops) := by
  unfold PatternProfile
  infer_instance

theorem twoQuery_check_of_mem {q : TwoQuery} (hq : q ∈ twoQueries) :
    q.check = true :=
  (List.all_eq_true.mp twoQueries_checked) q hq

def TwoQueryFacts (q : TwoQuery) : Prop :=
  q.v ≤ 10 ∧
    q.weight + q.pattern.charge + q.loops = q.v ∧
    q.pattern.rows =
      q.pattern.single1 + q.pattern.single2 + q.pattern.single3 +
        q.pattern.double ∧
    q.pattern.charge =
      q.pattern.single1 + 2 * q.pattern.single2 +
        3 * q.pattern.single3 + 2 * q.pattern.double

instance (q : TwoQuery) : Decidable (TwoQueryFacts q) := by
  unfold TwoQueryFacts
  infer_instance

theorem twoQueries_facts_checked :
    twoQueries.all (fun q => decide (TwoQueryFacts q)) = true := by
  native_decide

theorem twoQuery_facts {q : TwoQuery} (hq : q ∈ twoQueries) :
    TwoQueryFacts q := by
  have h := (List.all_eq_true.mp twoQueries_facts_checked) q hq
  exact of_decide_eq_true h

theorem two_mark_cap {q : TwoQuery} (hq : q ∈ twoQueries)
    (rows : List MarkedRow) (htrail : ModelTrail rows)
    (hprofile : PatternProfile rows q.pattern q.resets q.weight q.loops) :
    rows.length ≤ q.cap := by
  let core := eraseLoops rows
  have hcore := modelTrail_eraseLoops rows htrail
  have htally := modelTally_eraseLoops rows htrail.1
  rcases hprofile with ⟨hr, hw, hl, hs1, hs2, hs3, hd⟩
  have hcoreProfile : PatternProfile core q.pattern q.resets q.weight 0 := by
    simp [PatternProfile, core, htally, hr, hw, hs1, hs2, hs3, hd]
  have hfacts := twoQuery_facts hq
  have hfullEq : (modelTally core).fulls = (modelTally rows).fulls := by
    simpa [core] using congrArg Tally.fulls htally
  by_contra hcap
  have hlenEq := length_eq_tallyRows rows htrail.1
  simp [tallyRows, hr, hl, hs1, hs2, hs3, hd] at hlenEq
  have hmatch : ModelMatches q.upperBudget core := by
    rcases hcoreProfile with ⟨cr, cw, cl, cs1, cs2, cs3, cd⟩
    simp [ModelMatches, TwoQuery.upperBudget, cr, cw, cl, cs1, cs2, cs3, cd]
    rcases hfacts with ⟨hv, hchargeEq, hrows, hpatternCharge⟩
    omega
  have hcharge : (core.map MarkedRow.charge).sum ≤ 20 := by
    rw [charge_sum_eq_tally core hcore.1]
    rcases hcoreProfile with ⟨cr, cw, cl, cs1, cs2, cs3, cd⟩
    simp [tallyCharge, cw, cl, cs1, cs2, cs3, cd]
    rcases hfacts with ⟨hv, hchargeEq, hrows, hpatternCharge⟩
    omega
  have hlen := markedTrail_length_le_30 core hcore.1 hcore.2.2 hcharge
  have hempty : phaseSearch 30 q.upperBudget = false := by
    have hc := twoQuery_check_of_mem hq
    simpa [TwoQuery.check] using hc
  exact no_trail_of_phase_mirror_empty 30 q.upperBudget hempty core
    hcore hmatch hlen

/-! ## Phase (7.4) -/

def phase74Table : List (Nat × Nat) :=
  [(0,4), (1,6), (2,8), (3,8), (4,10), (5,10)]

theorem phase74_to_cTable {x cap : Nat}
    (hmem : (x, cap) ∈ phase74Table) :
    (x, 2 * x, cap) ∈ Superperm6.cTable := by
  simp only [phase74Table, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  all_goals
    injection h with hx hcap
    subst x
    subst cap
    native_decide

theorem phase74 {x cap : Nat} (hmem : (x, cap) ∈ phase74Table) :
    ∀ rows : List MarkedRow, ModelTrail rows →
      OrdinaryProfile rows x (2 * x) → (modelTally rows).fulls ≤ cap := by
  exact (cTable_entry (phase74_to_cTable hmem)).1

theorem phase74_le_four_add_two {x cap : Nat}
    (hmem : (x, cap) ∈ phase74Table) : cap ≤ 4 + 2 * x := by
  simp only [phase74Table, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h
  all_goals
    injection h with hx hcap
    subst x
    subst cap
    omega

end Superperm6.Section57Closure
