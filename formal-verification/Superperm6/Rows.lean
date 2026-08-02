import Superperm6.Basic

/-!
# Cyclic rows and the full-block successor

This file formalizes the definition-level finite row model from Sections 5--6
and proves the full-block successor lemma by exhaustive trusted native
evaluation over the 720 oriented starts.
-/

namespace Superperm6

/-- Endpoint triples use the same list operations as words.  The concrete
constructors below prove that every endpoint exposed by the row model has
length three; the abstract surgery layer only needs endpoint equality. -/
abbrev Triple := List Symbol6

def alpha (p : Perm6) : Triple := (permWord p).take 3

@[simp] theorem alpha_length (p : Perm6) : (alpha p).length = 3 := by
  simp [alpha]

/-- Inverse rotation, using `R^5` because `R` has order six. -/
def Rinv (p : Perm6) : Perm6 := (R^[5]) p

structure Row where
  start : Perm6
  /-- Stored as `0`--`4`; the mathematical row length is `lengthCode + 1`. -/
  lengthCode : Fin 5
  deriving DecidableEq, Fintype

def Row.length (row : Row) : ℕ := row.lengthCode.val + 1

def Row.lastState (row : Row) : Perm6 :=
  (F^[row.lengthCode.val]) row.start

def Row.beta (row : Row) : Triple :=
  (permWord (Rinv row.lastState)).drop 3

@[simp] theorem Row.beta_length (row : Row) : row.beta.length = 3 := by
  simp [Row.beta]

def Row.block (row : Row) : Finset Perm6 := fBlock row.start

def Row.classMask (row : Row) : Finset (Finset Perm6) :=
  ((Finset.range row.length).image fun i => rClass ((F^[i]) row.start))

theorem oriented_row_count : Fintype.card Row = 3600 := by
  native_decide

def rowOfLength (p : Perm6) (length : Fin 5) : Row := ⟨p, length⟩

def tripleAt (p : Perm6) (i j k : Fin 6) : Triple := [p i, p j, p k]

@[simp] theorem tripleAt_length (p : Perm6) (i j k : Fin 6) :
    (tripleAt p i j k).length = 3 := by
  simp [tripleAt]

/-- The complete endpoint table (5.3).  Codes `0`--`4` represent lengths
`1`--`5`, respectively. -/
theorem row_endpoint_table (p : Perm6) :
    (rowOfLength p 0).beta = tripleAt p 2 3 4 ∧
    (rowOfLength p 1).beta = tripleAt p 3 4 0 ∧
    (rowOfLength p 2).beta = tripleAt p 4 0 1 ∧
    (rowOfLength p 3).beta = tripleAt p 0 1 2 ∧
    (rowOfLength p 4).beta = tripleAt p 1 2 3 := by
  native_decide +revert

theorem length_four_row_is_loop (p : Perm6) :
    (rowOfLength p 3).beta = alpha p := by
  native_decide +revert

def fullRow (p : Perm6) : Row := rowOfLength p 4

def fullClassMask (p : Perm6) : Finset (Finset Perm6) :=
  (fBlock p).image rClass

def FullCompatibleDisjoint (p q : Perm6) : Prop :=
  (fullRow p).beta = alpha q ∧ Disjoint (fullClassMask p) (fullClassMask q)

instance (p q : Perm6) : Decidable (FullCompatibleDisjoint p q) :=
  inferInstanceAs (Decidable
    ((fullRow p).beta = alpha q ∧ Disjoint (fullClassMask p) (fullClassMask q)))

private def gIndexFn : Symbol6 → Symbol6
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 4
  | ⟨_, _⟩ => 5

private def gIndexInvFn : Symbol6 → Symbol6
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 4
  | ⟨_, _⟩ => 5

def gIndex : Equiv.Perm Symbol6 where
  toFun := gIndexFn
  invFun := gIndexInvFn
  left_inv := by native_decide
  right_inv := by native_decide

/-- `G(a,b,c,d,e,z) = (b,c,d,a,e,z)`. -/
def G (p : Perm6) : Perm6 := gIndex.trans p

/-- Lemma 6.1, including uniqueness among all 720 possible next starts. -/
theorem full_block_successor : ∀ p q : Perm6,
    FullCompatibleDisjoint p q ↔ q = G p := by
  native_decide

theorem G_order_four : ∀ p : Perm6, (G^[4]) p = p := by
  native_decide

theorem first_four_G_images_distinct (p : Perm6) :
    ((Finset.range 4).image fun i => (G^[i]) p).card = 4 := by
  native_decide +revert

theorem fullClassMask_nonempty (p : Perm6) : (fullClassMask p).Nonempty := by
  native_decide +revert

/-- A class-disjoint compatible segment cannot contain five full rows.  This
is the analytic pruning rule (P1), derived from the successor theorem and
`G^4 = id`. -/
theorem no_five_pairwise_disjoint_full_rows
    (p0 p1 p2 p3 p4 : Perm6)
    (h01 : FullCompatibleDisjoint p0 p1)
    (h12 : FullCompatibleDisjoint p1 p2)
    (h23 : FullCompatibleDisjoint p2 p3)
    (h34 : FullCompatibleDisjoint p3 p4)
    (h04 : Disjoint (fullClassMask p0) (fullClassMask p4)) : False := by
  have e01 : p1 = G p0 := (full_block_successor p0 p1).mp h01
  have e12 : p2 = G p1 := (full_block_successor p1 p2).mp h12
  have e23 : p3 = G p2 := (full_block_successor p2 p3).mp h23
  have e34 : p4 = G p3 := (full_block_successor p3 p4).mp h34
  have ep4 : p4 = p0 := by
    rw [e34, e23, e12, e01]
    simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
      (G_order_four p0)
  rw [ep4] at h04
  obtain ⟨c, hc⟩ := fullClassMask_nonempty p0
  exact (Finset.disjoint_left.mp h04) hc hc

end Superperm6
