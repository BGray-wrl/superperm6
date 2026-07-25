import Section57Closure.SearchCore
import Superperm6.Consequences

/-!
# Reflected numeric checks for one-trail capacities

This module isolates the expensive `native_decide` batches.  The public
model-level consequences are proved in `Capacity.lean` from these equalities
and the completeness theorems in `SearchCore.lean`.
-/

namespace Superperm6.Section57Closure

open Superperm6
open SearchCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option profiler true

def OrdinaryProfile (rows : List MarkedRow) (X H : Nat) : Prop :=
  let t := modelTally rows
  t.resets = X ∧ t.weight = H ∧ t.loops = 0 ∧
    t.single1 = 0 ∧ t.single2 = 0 ∧ t.single3 = 0 ∧ t.double = 0

instance (rows : List MarkedRow) (X H : Nat) :
    Decidable (OrdinaryProfile rows X H) := by
  unfold OrdinaryProfile
  infer_instance

/-! ## Appendix-B `c(X,H)` checks -/

structure CQuery where
  X : Nat
  H : Nat
  cap : Nat
  deriving DecidableEq, Repr

def cQueries : List CQuery :=
  Superperm6.cTable.map fun q => ⟨q.1, q.2.1, q.2.2⟩

def CQuery.upperBudget (q : CQuery) : Budget :=
  { fullNeed := q.cap + 1, resets := q.X, weight := q.H }

def CQuery.witnessBudget (q : CQuery) : Budget :=
  { fullNeed := q.cap, resets := q.X, weight := q.H }

def CQuery.witness (q : CQuery) : List MarkedRow :=
  decodedPhaseWitness 30 q.witnessBudget

def CQuery.check (q : CQuery) : Bool :=
  let witness := q.witness
  phaseSearch 30 q.upperBudget == false &&
    decide (ModelTrail witness) &&
    decide (OrdinaryProfile witness q.X q.H) &&
    decide ((modelTally witness).fulls = q.cap)

def cShardA : List CQuery := cQueries.filter fun q => q.X ≤ 3
def cShardB : List CQuery := cQueries.filter fun q => q.X = 4
def cShardC : List CQuery := cQueries.filter fun q => q.X = 5
def cShardD : List CQuery := cQueries.filter fun q => q.X = 6
def cShardE : List CQuery := cQueries.filter fun q => 7 ≤ q.X

/-! ## Audited strictly-interior one-mark table `Φ(c,w,x)` -/

structure PhiQuery where
  c : Nat
  w : Nat
  x : Nat
  cap : Nat
  deriving DecidableEq, Repr

def singleBudget (fullNeed c x w : Nat) : Budget :=
  { fullNeed, resets := x, weight := w,
    single1 := if c = 1 then 1 else 0,
    single2 := if c = 2 then 1 else 0,
    single3 := if c = 3 then 1 else 0 }

def PhiQuery.upperBudget (q : PhiQuery) : Budget :=
  singleBudget (q.cap + 1) q.c q.x q.w

def PhiQuery.witnessBudget (q : PhiQuery) : Budget :=
  singleBudget q.cap q.c q.x q.w

def PhiQuery.witness (q : PhiQuery) : List MarkedRow :=
  decodedPhaseWitness 30 q.witnessBudget

def PhiQuery.check (q : PhiQuery) : Bool :=
  let witness := q.witness
  phaseSearch 30 q.upperBudget == false &&
    decide (ModelTrail witness) &&
    decide (ModelMatches q.witnessBudget witness) &&
    decide ((modelTally witness).fulls = q.cap)

def phiTable : List (Nat × Nat × Nat × Nat) :=
  [ (1,0,0,3),
    (1,2,1,5), (1,3,1,5), (1,4,1,6),
    (1,4,2,7), (1,5,2,7), (1,6,2,8), (1,7,2,8), (1,8,2,8),
    (1,6,3,7), (1,7,3,9), (1,8,3,10), (1,9,3,10),
      (1,10,3,10), (1,11,3,10), (1,12,3,10),
    (1,8,4,9), (1,9,4,10), (1,10,4,11), (1,11,4,12),
      (1,12,4,12), (1,13,4,12), (1,14,4,12),
    (1,10,5,9), (1,11,5,11), (1,12,5,13), (1,13,5,14),
      (1,14,5,14),
    (1,12,6,10), (1,13,6,12), (1,14,6,15),
    (1,14,7,11),
    (2,0,0,3),
    (2,2,1,5), (2,3,1,5), (2,4,1,6),
    (2,4,2,7), (2,5,2,7), (2,6,2,8), (2,7,2,8), (2,8,2,8),
    (2,6,3,8), (2,7,3,9), (2,8,3,10), (2,9,3,10),
      (2,10,3,10), (2,11,3,10), (2,12,3,10),
    (2,8,4,10), (2,9,4,11), (2,10,4,12), (2,11,4,12),
      (2,12,4,12), (2,13,4,12),
    (2,10,5,10), (2,11,5,12), (2,12,5,14), (2,13,5,14),
    (2,12,6,11), (2,13,6,13),
    (3,0,0,6),
    (3,2,1,8), (3,3,1,8), (3,4,1,8),
    (3,4,2,8), (3,5,2,10), (3,6,2,10), (3,7,2,10), (3,8,2,10),
    (3,6,3,10), (3,7,3,11), (3,8,3,12), (3,9,3,12),
      (3,10,3,12), (3,11,3,12), (3,12,3,11),
    (3,8,4,10), (3,9,4,12), (3,10,4,14), (3,11,4,14),
      (3,12,4,14),
    (3,10,5,11), (3,11,5,14), (3,12,5,16),
    (3,12,6,12) ]

def phiQueries : List PhiQuery :=
  phiTable.map fun q => ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩

def phiShard1a := phiQueries.filter fun q => q.c = 1 ∧ q.x ≤ 3
def phiShard1b := phiQueries.filter fun q => q.c = 1 ∧ 4 ≤ q.x
def phiShard2a := phiQueries.filter fun q => q.c = 2 ∧ q.x ≤ 3
def phiShard2b := phiQueries.filter fun q => q.c = 2 ∧ 4 ≤ q.x
def phiShard3a := phiQueries.filter fun q => q.c = 3 ∧ q.x ≤ 3
def phiShard3b := phiQueries.filter fun q => q.c = 3 ∧ 4 ≤ q.x

/-! ## Same-trail two-mark strict caps -/

structure MarkPattern where
  single1 : Nat := 0
  single2 : Nat := 0
  single3 : Nat := 0
  double : Nat := 0
  charge : Nat
  rows : Nat
  deriving DecidableEq, Repr

def twoPatterns : List MarkPattern :=
  [ ⟨0,0,0,1,2,1⟩,
    ⟨2,0,0,0,2,2⟩, ⟨1,1,0,0,3,2⟩, ⟨1,0,1,0,4,2⟩,
    ⟨0,2,0,0,4,2⟩, ⟨0,1,1,0,5,2⟩, ⟨0,0,2,0,6,2⟩ ]

def twoStrictCaps : List (Nat × Nat) :=
  [(2,4), (3,5), (4,7), (5,8), (6,10), (7,11), (8,12),
    (9,13), (10,14)]

structure TwoQuery where
  v : Nat
  cap : Nat
  pattern : MarkPattern
  loops : Nat
  resets : Nat
  weight : Nat
  deriving DecidableEq, Repr

def TwoQuery.upperBudget (q : TwoQuery) : Budget :=
  { fullNeed := q.cap + 1 - (q.loops + q.resets + q.pattern.rows),
    resets := q.resets, weight := q.weight,
    single1 := q.pattern.single1, single2 := q.pattern.single2,
    single3 := q.pattern.single3, double := q.pattern.double }

def TwoQuery.check (q : TwoQuery) : Bool :=
  phaseSearch 30 q.upperBudget == false

def twoQueries : List TwoQuery :=
  twoStrictCaps.flatMap fun vc =>
    let v := vc.1
    let cap := vc.2
    (List.range (v + 1)).flatMap fun J =>
      twoPatterns.flatMap fun p =>
        if p.charge + J ≤ v then
          let H := v - p.charge - J
          (List.range (H / 2 + 1)).filterMap fun X =>
            if 2 * X ≤ H ∧ H ≤ 4 * X then
              some ⟨v, cap, p, J, X, H⟩
            else none
        else []

def twoShardA := twoQueries.filter fun q => q.v ≤ 4
def twoShardB := twoQueries.filter fun q => 5 ≤ q.v ∧ q.v ≤ 7
def twoShardC := twoQueries.filter fun q => 8 ≤ q.v

/-! ## Cached native batches -/

theorem cQueries_partition :
    cQueries = cShardA ++ cShardB ++ cShardC ++ cShardD ++ cShardE := by
  native_decide

theorem cShardA_checked : cShardA.all CQuery.check = true := by
  native_decide
theorem cShardB_checked : cShardB.all CQuery.check = true := by
  native_decide
theorem cShardC_checked : cShardC.all CQuery.check = true := by
  native_decide
theorem cShardD_checked : cShardD.all CQuery.check = true := by
  native_decide
theorem cShardE_checked : cShardE.all CQuery.check = true := by
  native_decide

theorem cQueries_checked : cQueries.all CQuery.check = true := by
  rw [cQueries_partition]
  simp only [List.all_append, cShardA_checked, cShardB_checked,
    cShardC_checked, cShardD_checked, cShardE_checked, Bool.true_and]

theorem phiQueries_partition :
    phiQueries =
      phiShard1a ++ phiShard1b ++ phiShard2a ++ phiShard2b ++
        phiShard3a ++ phiShard3b := by
  native_decide

theorem phiShard1a_checked : phiShard1a.all PhiQuery.check = true := by
  native_decide
theorem phiShard1b_checked : phiShard1b.all PhiQuery.check = true := by
  native_decide
theorem phiShard2a_checked : phiShard2a.all PhiQuery.check = true := by
  native_decide
theorem phiShard2b_checked : phiShard2b.all PhiQuery.check = true := by
  native_decide
theorem phiShard3a_checked : phiShard3a.all PhiQuery.check = true := by
  native_decide
theorem phiShard3b_checked : phiShard3b.all PhiQuery.check = true := by
  native_decide

theorem phiQueries_checked : phiQueries.all PhiQuery.check = true := by
  rw [phiQueries_partition]
  simp only [List.all_append, phiShard1a_checked, phiShard1b_checked,
    phiShard2a_checked, phiShard2b_checked, phiShard3a_checked,
    phiShard3b_checked, Bool.true_and]

theorem twoQueries_partition :
    twoQueries = twoShardA ++ twoShardB ++ twoShardC := by
  native_decide

theorem twoShardA_checked : twoShardA.all TwoQuery.check = true := by
  native_decide
theorem twoShardB_checked : twoShardB.all TwoQuery.check = true := by
  native_decide
theorem twoShardC_checked : twoShardC.all TwoQuery.check = true := by
  native_decide

theorem twoQueries_checked : twoQueries.all TwoQuery.check = true := by
  rw [twoQueries_partition]
  simp only [List.all_append, twoShardA_checked, twoShardB_checked,
    twoShardC_checked, Bool.true_and]

end Superperm6.Section57Closure
