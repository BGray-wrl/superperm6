import Superperm6.Coarsen
import Superperm6.PermutationMap

/-!
# Compact reflected data for ordinary and marked row trails

This module reflects the finite `Row` / `MarkedRow` model into small numeric
records.  The search itself only compares triple codes and bitmasks.  The
important part is the proof below: every admissible model trail, after the
standard simultaneous relabelling which makes its first start `1`, follows a
branch of the reflected search.

The boolean search is threshold based.  Ordinary resets, loops, and each kind
of marked row are exact budgets; `fullNeed` is a lower bound.  Consequently a
single traversal shares all prefixes and accepts every length word meeting the
threshold.
-/

namespace Superperm6.Section57Closure

open Superperm6

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
set_option profiler true

namespace SearchCore

abbrev W := List (Fin 6)
abbrev StateCode := Fin 720
abbrev ClassCode := Fin 120
abbrev BlockCode := Fin 144
abbrev TripleCode := Fin 216

def rotL5 : W → W
  | [a, b, c, d, e, f] => [b, c, d, e, a, f]
  | w => w

def rotL6 : W → W
  | [a, b, c, d, e, f] => [b, c, d, e, f, a]
  | w => w

def iter (f : W → W) : Nat → W → W
  | 0, w => w
  | n + 1, w => iter f n (f w)

def wcode (w : W) : Nat :=
  w.foldl (fun acc x => acc * 6 + x.val) 0

def tripleNatCode : List (Fin 6) → Nat
  | a :: b :: c :: _ => a.val * 36 + b.val * 6 + c.val
  | _ => 0

def alphaNatCode : W → Nat
  | a :: b :: c :: _ => a.val * 36 + b.val * 6 + c.val
  | _ => 0

def betaNatCode : W → Nat
  | _ :: _ :: c :: d :: e :: _ => c.val * 36 + d.val * 6 + e.val
  | _ => 0

def allWords : List W := (List.finRange 6).permutations

def classCode (w : W) : Nat :=
  ((List.range 6).map (fun k => wcode (iter rotL6 k w))).foldl min (wcode w)

def blockCode (w : W) : Nat :=
  ((List.range 5).map (fun k => wcode (iter rotL5 k w))).foldl min (wcode w)

def classReps : List Nat := (allWords.map classCode).dedup
def blockReps : List Nat := (allWords.map blockCode).dedup

def classId (w : W) : Nat := classReps.idxOf (classCode w)
def blockId (w : W) : Nat := blockReps.idxOf (blockCode w)

def betaCodeOf (w : W) (lengthCode : Nat) : Nat :=
  betaNatCode (iter rotL5 lengthCode w)

theorem classReps_length : classReps.length = 120 := by native_decide
theorem blockReps_length : blockReps.length = 144 := by native_decide

theorem classId_lt (p : Perm6) : classId (permWord p) < 120 := by
  native_decide +revert

theorem blockId_lt (p : Perm6) : blockId (permWord p) < 144 := by
  native_decide +revert

theorem alphaNatCode_lt (p : Perm6) : alphaNatCode (permWord p) < 216 := by
  native_decide +revert

theorem betaCodeOf_lt (p : Perm6) (L : Fin 5) :
    betaCodeOf (permWord p) L.val < 216 := by
  native_decide +revert

def classCodeFin (p : Perm6) : ClassCode :=
  ⟨classId (permWord p), classId_lt p⟩

def blockCodeFin (p : Perm6) : BlockCode :=
  ⟨blockId (permWord p), blockId_lt p⟩

def alphaCodeFin (p : Perm6) : TripleCode :=
  ⟨alphaNatCode (permWord p), alphaNatCode_lt p⟩

def betaCodeFin (r : Row) : TripleCode :=
  ⟨betaCodeOf (permWord r.start) r.lengthCode.val,
    betaCodeOf_lt r.start r.lengthCode⟩

/-! ## Agreement anchors with the mathematical row model -/

theorem beta_agreement (p : Perm6) (L : Fin 5) :
    betaCodeOf (permWord p) L.val =
      tripleNatCode (rowOfLength p L).beta := by
  native_decide +revert

theorem alpha_agreement (p : Perm6) :
    alphaNatCode (permWord p) = tripleNatCode (alpha p) := by
  native_decide +revert

theorem classCode_R_invariant (p : Perm6) :
    classCode (permWord (R p)) = classCode (permWord p) := by
  native_decide +revert

theorem blockCode_F_invariant (p : Perm6) :
    blockCode (permWord (F p)) = blockCode (permWord p) := by
  native_decide +revert

theorem classId_eq_iff_rClass (p q : Perm6) :
    classId (permWord p) = classId (permWord q) ↔ rClass p = rClass q := by
  have hmem : classId (permWord p) = classId (permWord q) ↔ q ∈ rClass p := by
    native_decide +revert
  constructor
  · intro h
    exact (rClass_eq_of_mem p q (hmem.mp h)).symm
  · intro h
    apply hmem.mpr
    rw [h]
    exact self_mem_rClass q

theorem blockId_eq_iff_fBlock (p q : Perm6) :
    blockId (permWord p) = blockId (permWord q) ↔ fBlock p = fBlock q := by
  have hmem : blockId (permWord p) = blockId (permWord q) ↔ q ∈ fBlock p := by
    native_decide +revert
  constructor
  · intro h
    exact (fBlock_eq_of_mem p q (hmem.mp h)).symm
  · intro h
    apply hmem.mpr
    rw [h]
    exact self_mem_fBlock q

private theorem tripleNatCode_injective_of_length_three
    {x y : List (Fin 6)} (hx : x.length = 3) (hy : y.length = 3)
    (hcode : tripleNatCode x = tripleNatCode y) : x = y := by
  rcases List.length_eq_three.mp hx with ⟨a, b, c, rfl⟩
  rcases List.length_eq_three.mp hy with ⟨a', b', c', rfl⟩
  have h : a = a' ∧ b = b' ∧ c = c' := by
    native_decide +revert
  simp_all

theorem beta_alpha_code_iff (x y : Row) :
    betaCodeOf (permWord x.start) x.lengthCode.val =
        alphaNatCode (permWord y.start) ↔
      RowCompatible x y := by
  rw [beta_agreement, alpha_agreement]
  constructor
  · intro h
    unfold RowCompatible
    apply tripleNatCode_injective_of_length_three
    · simp [Row.beta, permWord_length]
    · simp [alpha, permWord_length]
    · exact h
  · intro h
    exact congrArg tripleNatCode h

/-! ## Marked rows and compact bitmasks -/

def omittedBits (s : Finset (Fin 5)) : Nat :=
  (List.finRange 5).foldl
    (fun m i => if i ∈ s then m ||| (1 <<< i.val) else m) 0

def bitsFinset (m : Nat) : Finset (Fin 5) :=
  Finset.univ.filter fun i => m.testBit i.val

def allowedOmissionBits (L : Fin 5) : List Nat :=
  match L.val with
  | 0 => [0]
  | 1 => [0]
  | 2 => [0, 2]
  | 3 => [0, 2, 4, 6]
  | _ => [0, 2, 4, 8, 6, 12, 14, 10]

/-- Exactly the unmarked rows, one strictly-interior contiguous omission run,
or the unique two-run pattern `{1,3}`. -/
def Admissible (x : MarkedRow) : Prop :=
  x.omitted = ∅ ∨
    (x.OmissionsInterior ∧ x.omitted.Nonempty ∧
      (x.omissionRuns = 1 ∨
        (x.omissionRuns = 2 ∧ x.row.length = 5 ∧
          x.omitted = {(1 : Fin 5), (3 : Fin 5)})))

instance (x : MarkedRow) : Decidable (Admissible x) := by
  unfold Admissible
  infer_instance

def visibleClassIds (x : MarkedRow) : Finset Nat :=
  ((Finset.range x.row.length).filter
    (fun i => ∀ j ∈ x.omitted, j.val ≠ i)).image
      fun i => classId (permWord ((F^[i]) x.row.start))

def bitMask : List Nat → Nat
  | [] => 0
  | i :: is => (1 <<< i) ||| bitMask is

def visibleBits (x : MarkedRow) : Nat :=
  bitMask (((List.range x.row.length).filter
    (fun i => ∀ j ∈ x.omitted, j.val ≠ i)).map
      fun i => classId (permWord ((F^[i]) x.row.start)))

structure MirrorMarkedRow where
  start : Perm6
  lengthCode : Fin 5
  omissions : Nat
  block : Nat
  visible : Nat
  beta : Nat
  charge : Nat
  runs : Nat
  deriving DecidableEq

def encode (x : MarkedRow) : MirrorMarkedRow where
  start := x.row.start
  lengthCode := x.row.lengthCode
  omissions := omittedBits x.omitted
  block := blockId (permWord x.row.start)
  visible := visibleBits x
  beta := betaCodeOf (permWord x.row.start) x.row.lengthCode.val
  charge := x.charge
  runs := x.omissionRuns

def decode (r : MirrorMarkedRow) : MarkedRow where
  row := rowOfLength r.start r.lengthCode
  omitted := bitsFinset r.omissions

def mkMirror (p : Perm6) (L : Fin 5) (bits : Nat) : MirrorMarkedRow :=
  encode ⟨rowOfLength p L, bitsFinset bits⟩

theorem encode_charge (x : MarkedRow) : (encode x).charge = x.charge := rfl
theorem encode_visible (x : MarkedRow) : (encode x).visible = visibleBits x := rfl

theorem bits_roundtrip_of_allowed (L : Fin 5) (m : Nat)
    (hm : m ∈ allowedOmissionBits L) :
    omittedBits (bitsFinset m) = m := by
  have hm16 : m < 16 := by
    fin_cases L <;> simp_all [allowedOmissionBits] <;> omega
  have hsmall : ∀ n : Fin 16,
      omittedBits (bitsFinset n.val) = n.val := by
    native_decide
  exact hsmall ⟨m, hm16⟩

private def markedRowEquiv : (Row × Finset (Fin 5)) ≃ MarkedRow where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.row, x.omitted)
  left_inv _ := rfl
  right_inv _ := rfl

local instance : Fintype MarkedRow :=
  Fintype.ofEquiv (Row × Finset (Fin 5)) markedRowEquiv

theorem admissible_iff_bits_allowed (x : MarkedRow) :
    Admissible x ↔ omittedBits x.omitted ∈ allowedOmissionBits x.row.lengthCode := by
  rcases x with ⟨⟨p, L⟩, s⟩
  have h := (show
      Admissible (⟨rowOfLength 1 L, s⟩ : MarkedRow) ↔
        omittedBits s ∈ allowedOmissionBits L by
      native_decide +revert)
  simpa [Admissible, MarkedRow.OmissionsInterior, MarkedRow.omissionRuns,
    Row.length, rowOfLength] using h

/-! A compact row is classified once, then budget updates are arithmetic. -/

inductive Kind where
  | full
  | reset (weight : Nat)
  | loop
  | single (charge : Nat)
  | double
  | invalid
  deriving DecidableEq, Repr

def modelKind (x : MarkedRow) : Kind :=
  if x.omitted = ∅ then
    if x.row.lengthCode.val = 4 then .full
    else if x.row.lengthCode.val = 3 then .loop
    else .reset (4 - x.row.lengthCode.val)
  else if x.omissionRuns = 1 then .single x.charge
  else if x.omissionRuns = 2 then .double
  else .invalid

def mirrorKind (r : MirrorMarkedRow) : Kind :=
  if r.omissions = 0 then
    if r.lengthCode.val = 4 then .full
    else if r.lengthCode.val = 3 then .loop
    else .reset (4 - r.lengthCode.val)
  else if r.runs = 1 then .single r.charge
  else if r.runs = 2 then .double
  else .invalid

theorem mirrorKind_encode (x : MarkedRow) (hx : Admissible x) :
    mirrorKind (encode x) = modelKind x := by
  rcases x with ⟨⟨p, L⟩, s⟩
  have h := (show
      Admissible (⟨rowOfLength 1 L, s⟩ : MarkedRow) →
        mirrorKind (encode ⟨rowOfLength 1 L, s⟩) =
          modelKind ⟨rowOfLength 1 L, s⟩ by
      native_decide +revert)
  simpa [Admissible, MarkedRow.OmissionsInterior, MarkedRow.omissionRuns,
    MarkedRow.charge, Row.length, rowOfLength, encode, modelKind, mirrorKind,
    omittedBits] using h hx

theorem admissible_kind_ne_invalid (x : MarkedRow) (hx : Admissible x) :
    modelKind x ≠ .invalid := by
  rcases x with ⟨⟨p, L⟩, s⟩
  have h := (show
      Admissible (⟨rowOfLength 1 L, s⟩ : MarkedRow) →
        modelKind ⟨rowOfLength 1 L, s⟩ ≠ .invalid by
      native_decide +revert)
  simpa [Admissible, MarkedRow.OmissionsInterior, MarkedRow.omissionRuns,
    MarkedRow.charge, Row.length, rowOfLength, modelKind] using h hx

end SearchCore

end Superperm6.Section57Closure
