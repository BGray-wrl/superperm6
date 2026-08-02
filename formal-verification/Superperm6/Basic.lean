import Mathlib

/-!
# Basic definitions and the exact overlap metric

This file formalizes the non-computational definitions in Sections 1--2 of
the manuscript.  The overlap cost is defined as the least shift at which a
suffix of the first word agrees with a prefix of the second word.  The proof
that it is a directed metric is generic for equal-length lists.
-/

namespace Superperm6

abbrev Symbol6 := Fin 6
abbrev Perm6 := Equiv.Perm Symbol6
abbrev Word := List Symbol6

/-- The six-letter word associated with a permutation. -/
def permWord (p : Perm6) : Word := List.ofFn p

@[simp] theorem permWord_length (p : Perm6) : (permWord p).length = 6 := by
  simp [permWord]

theorem permWord_nodup (p : Perm6) : (permWord p).Nodup := by
  change (List.ofFn p).Nodup
  exact List.nodup_ofFn.mpr p.injective

theorem permWord_injective : Function.Injective permWord := by
  intro p q h
  apply Equiv.ext
  intro i
  exact congrFun (List.ofFn_injective h) i

theorem card_perm6 : Fintype.card Perm6 = 720 := by
  norm_num [Fintype.card_perm]

/-- A permutation occurs as a contiguous six-symbol factor of `w`. -/
def Occurs (w : Word) (p : Perm6) : Prop := permWord p <:+: w

instance (w : Word) (p : Perm6) : Decidable (Occurs w p) :=
  List.decidableInfix (permWord p) w

/-- A word containing all `6!` permutations. -/
def IsSuperpermutation (w : Word) : Prop := ∀ p : Perm6, Occurs w p

instance (w : Word) : Decidable (IsSuperpermutation w) :=
  Fintype.decidableForallFintype

/-- A formulation of `s(6) = n` that does not hide existence in `Nat.find`. -/
def IsMinimumLength (n : ℕ) : Prop :=
  (∃ w : Word, IsSuperpermutation w ∧ w.length = n) ∧
  (∀ w : Word, IsSuperpermutation w → n ≤ w.length)

section Overlap

variable {α : Type*} [DecidableEq α]

/-- A shift `k` is compatible when the suffix remaining after dropping `k`
symbols from `x` is the corresponding prefix of `y`. -/
def OverlapCompatible (x y : List α) (k : ℕ) : Prop :=
  x.drop k = y.take (x.length - k)

instance (x y : List α) (k : ℕ) : Decidable (OverlapCompatible x y k) :=
  inferInstanceAs (Decidable (x.drop k = y.take (x.length - k)))

omit [DecidableEq α] in
private theorem overlap_exists (x y : List α) :
    ∃ k, OverlapCompatible x y k := by
  refine ⟨x.length, ?_⟩
  simp [OverlapCompatible]

/-- Least number of symbols which must be appended to an equal-length word
`x` in order for the result to end in `y`. -/
def overlapCost (x y : List α) : ℕ := Nat.find (overlap_exists x y)

theorem overlapCost_spec (x y : List α) :
    OverlapCompatible x y (overlapCost x y) :=
  Nat.find_spec (overlap_exists x y)

theorem overlapCost_le_length (x y : List α) : overlapCost x y ≤ x.length :=
  Nat.find_min' (overlap_exists x y)
    (show OverlapCompatible x y x.length by simp [OverlapCompatible])

theorem overlapCost_le_of_compatible {x y : List α} {k : ℕ}
    (h : OverlapCompatible x y k) : overlapCost x y ≤ k :=
  Nat.find_min' (overlap_exists x y) h

omit [DecidableEq α] in
theorem suffix_of_compatible {x y : List α} {k : ℕ}
    (h : OverlapCompatible x y k) :
    y <:+ x ++ y.drop (x.length - k) := by
  refine ⟨x.take k, ?_⟩
  calc
    x.take k ++ y =
        x.take k ++ (y.take (x.length - k) ++ y.drop (x.length - k)) := by
          rw [List.take_append_drop]
    _ = (x.take k ++ x.drop k) ++ y.drop (x.length - k) := by
          rw [h]
          simp only [List.append_assoc]
    _ = x ++ y.drop (x.length - k) := by rw [List.take_append_drop]

omit [DecidableEq α] in
theorem compatible_of_suffix {x y t : List α} {k : ℕ}
    (hlen : y.length = x.length) (ht : t.length = k) (hk : k ≤ x.length)
    (h : y <:+ x ++ t) : OverlapCompatible x y k := by
  rcases h with ⟨pre, hpre⟩
  have hprelen : pre.length = k := by
    have hlen := congrArg List.length hpre
    simp only [List.length_append] at hlen
    omega
  have hy : y = x.drop k ++ t := by
    calc
      y = (pre ++ y).drop k := by simp [hprelen]
      _ = (x ++ t).drop k := by rw [hpre]
      _ = x.drop k ++ t := List.drop_append_of_le_length hk
  have hdrop : (x.drop k).length = x.length - k := by simp
  calc
    x.drop k = (x.drop k ++ t).take (x.length - k) := by simp [hdrop]
    _ = y.take (x.length - k) := by rw [hy]

/-- `overlapCost` is minimal among *all* appended words, not merely among
the canonical suffixes of `y`. -/
theorem overlapCost_min {x y t : List α} {k : ℕ}
    (hlen : y.length = x.length) (ht : t.length = k)
    (h : y <:+ x ++ t) : overlapCost x y ≤ k := by
  by_cases hk : x.length ≤ k
  · exact (overlapCost_le_length x y).trans hk
  · exact Nat.find_min' (overlap_exists x y)
      (compatible_of_suffix hlen ht (Nat.le_of_lt (Nat.lt_of_not_ge hk)) h)

/-- The canonical symbols appended by an optimal overlap. -/
def optimalAppend (x y : List α) : List α :=
  y.drop (x.length - overlapCost x y)

theorem optimalAppend_length {x y : List α} (hlen : y.length = x.length) :
    (optimalAppend x y).length = overlapCost x y := by
  simp only [optimalAppend, List.length_drop, hlen]
  have hle := overlapCost_le_length x y
  omega

theorem optimalAppend_suffix {x y : List α} :
    y <:+ x ++ optimalAppend x y := by
  exact suffix_of_compatible (overlapCost_spec x y)

theorem overlapCost_self (x : List α) : overlapCost x x = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.find_min' (overlap_exists x x)
    (show OverlapCompatible x x 0 by simp [OverlapCompatible])

theorem overlapCost_triangle {x y z : List α}
    (hxy : y.length = x.length) (hyz : z.length = y.length) :
    overlapCost x z ≤ overlapCost x y + overlapCost y z := by
  let u := optimalAppend x y
  let v := optimalAppend y z
  have hyS : y <:+ x ++ u := optimalAppend_suffix
  have hzS : z <:+ y ++ v := optimalAppend_suffix
  rcases hyS with ⟨a, ha⟩
  rcases hzS with ⟨b, hb⟩
  have hzFinal : z <:+ x ++ (u ++ v) := by
    refine ⟨a ++ b, ?_⟩
    calc
      (a ++ b) ++ z = a ++ (b ++ z) := by simp [List.append_assoc]
      _ = a ++ (y ++ v) := by rw [hb]
      _ = (a ++ y) ++ v := by simp [List.append_assoc]
      _ = (x ++ u) ++ v := by rw [ha]
      _ = x ++ (u ++ v) := by simp [List.append_assoc]
  apply overlapCost_min (hyz.trans hxy)
    (show (u ++ v).length = overlapCost x y + overlapCost y z by
      simp [u, v, optimalAppend_length hxy, optimalAppend_length hyz])
    hzFinal

theorem overlapCost_pos_of_ne {x y : List α} (hlen : y.length = x.length)
    (hne : x ≠ y) : 0 < overlapCost x y := by
  apply Nat.pos_of_ne_zero
  intro hzero
  have h := overlapCost_spec x y
  rw [hzero] at h
  have hxy : x = y := by simpa [OverlapCompatible, ← hlen] using h
  exact hne hxy

end Overlap

/-- Directed append cost on six-symbol permutations. -/
def d (p q : Perm6) : ℕ := overlapCost (permWord p) (permWord q)

@[simp] theorem d_self (p : Perm6) : d p p = 0 := overlapCost_self _

theorem d_le_six (p q : Perm6) : d p q ≤ 6 := by
  simpa [d] using overlapCost_le_length (permWord p) (permWord q)

theorem d_pos_of_ne {p q : Perm6} (h : p ≠ q) : 0 < d p q := by
  apply overlapCost_pos_of_ne (by simp)
  exact fun hpq => h (permWord_injective hpq)

theorem d_triangle (p q r : Perm6) : d p r ≤ d p q + d q r := by
  exact overlapCost_triangle (by simp) (by simp)

/-! ## The rotation and insertion maps -/

private def rotIndexFn : Symbol6 → Symbol6
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5
  | ⟨_, _⟩ => 0

private def insertIndexFn : Symbol6 → Symbol6
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 0
  | ⟨_, _⟩ => 5

private def nondecompTwoIndexFn : Symbol6 → Symbol6
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 4
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 1
  | ⟨_, _⟩ => 0

private def rotIndexInvFn : Symbol6 → Symbol6
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3
  | ⟨_, _⟩ => 4

private def insertIndexInvFn : Symbol6 → Symbol6
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 3
  | ⟨_, _⟩ => 5

private def nondecompTwoIndexInvFn : Symbol6 → Symbol6
  | ⟨0, _⟩ => 5
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨_, _⟩ => 3

def rotIndex : Equiv.Perm Symbol6 where
  toFun := rotIndexFn
  invFun := rotIndexInvFn
  left_inv := by native_decide
  right_inv := by native_decide

def insertIndex : Equiv.Perm Symbol6 where
  toFun := insertIndexFn
  invFun := insertIndexInvFn
  left_inv := by native_decide
  right_inv := by native_decide

def nondecompTwoIndex : Equiv.Perm Symbol6 where
  toFun := nondecompTwoIndexFn
  invFun := nondecompTwoIndexInvFn
  left_inv := by native_decide
  right_inv := by native_decide

/-- `R(abcdef) = bcdefa`. -/
def R (p : Perm6) : Perm6 := rotIndex.trans p

/-- `F(abcdef) = bcdeaf`. -/
def F (p : Perm6) : Perm6 := insertIndex.trans p

/-- The nondecomposable cost-two successor `abcdef ↦ cdefba`. -/
def N₂ (p : Perm6) : Perm6 := nondecompTwoIndex.trans p

def finiteOrbit [Fintype α] [DecidableEq α] (f : α → α) (n : ℕ) (x : α) : Finset α :=
  (Finset.range n).image fun i => (f^[i]) x

def rClass (p : Perm6) : Finset Perm6 := finiteOrbit R 6 p
def fBlock (p : Perm6) : Finset Perm6 := finiteOrbit F 5 p

def allRClasses : Finset (Finset Perm6) := Finset.univ.image rClass
def allFBlocks : Finset (Finset Perm6) := Finset.univ.image fBlock

theorem R_order_six : ∀ p : Perm6, (R^[6]) p = p := by native_decide
theorem F_order_five : ∀ p : Perm6, (F^[5]) p = p := by native_decide

theorem rClass_card (p : Perm6) : (rClass p).card = 6 := by native_decide +revert
theorem fBlock_card (p : Perm6) : (fBlock p).card = 5 := by native_decide +revert
theorem number_of_rClasses : allRClasses.card = 120 := by native_decide
theorem number_of_fBlocks : allFBlocks.card = 144 := by native_decide

theorem cost_one_successor : ∀ p q : Perm6, d p q = 1 ↔ q = R p := by native_decide

theorem cost_two_successors : ∀ p q : Perm6,
    d p q = 2 ↔ q = R (R p) ∨ q = N₂ p := by native_decide

theorem cost_three_outdegree (p : Perm6) :
    ((Finset.univ : Finset Perm6).filter fun q => d p q = 3).card = 6 := by
  native_decide +revert

end Superperm6
