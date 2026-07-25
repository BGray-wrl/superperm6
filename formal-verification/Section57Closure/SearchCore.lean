import Section57Closure.SearchCoreData

namespace Superperm6.Section57Closure.SearchCore

open Superperm6

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
set_option profiler true

def visibleIdList (x : MarkedRow) : List Nat :=
  ((List.range x.row.length).filter
    (fun i => ∀ j ∈ x.omitted, j.val ≠ i)).map
      fun i => classId (permWord ((F^[i]) x.row.start))

theorem visibleBits_eq_bitMask (x : MarkedRow) :
    visibleBits x = bitMask (visibleIdList x) := rfl

@[simp] theorem testBit_one (i : Nat) :
    Nat.testBit 1 i = decide (i = 0) := by
  cases i with
  | zero => simp
  | succ i =>
      have hlt : 1 < 2 ^ (i + 1) :=
        one_lt_pow₀ one_lt_two (by omega)
      have h := Nat.testBit_eq_false_of_lt hlt
      simpa using h

@[simp] theorem testBit_one_shift (x i : Nat) :
    (1 <<< x).testBit i = decide (i = x) := by
  by_cases hix : i = x
  · subst i
    simp
  · by_cases hle : x ≤ i
    · have hsub : i - x ≠ 0 := by omega
      simp [hle, hsub, hix, testBit_one]
    · simp [hle, hix]

@[simp] theorem testBit_bitMask (xs : List Nat) (i : Nat) :
    (bitMask xs).testBit i = decide (i ∈ xs) := by
  induction xs with
  | nil => simp [bitMask]
  | cons x xs ih =>
      rw [bitMask, Nat.testBit_lor, testBit_one_shift, ih]
      by_cases hix : i = x
      · subst i
        simp
      · by_cases him : i ∈ xs <;> simp [hix, him, eq_comm]

theorem bitMask_land_eq_zero_iff (xs ys : List Nat) :
    bitMask xs &&& bitMask ys = 0 ↔ List.Disjoint xs ys := by
  constructor
  · intro h
    rw [List.disjoint_left]
    intro i hix hiy
    have ht := congrArg (fun n => n.testBit i) h
    simp [Nat.testBit_land, hix, hiy] at ht
  · intro h
    apply Nat.zero_of_testBit_eq_false
    intro i
    rw [Nat.testBit_land, testBit_bitMask, testBit_bitMask]
    rw [List.disjoint_left] at h
    by_cases hix : i ∈ xs
    · have hiy : i ∉ ys := fun hiy => h hix hiy
      simp [hix, hiy]
    · simp [hix]

theorem visibleIdList_disjoint_iff (x y : MarkedRow) :
    List.Disjoint (visibleIdList x) (visibleIdList y) ↔
      Disjoint x.visibleMask y.visibleMask := by
  rw [List.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h C hx hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, hclass⟩
    have hi' : classId (permWord ((F^[i]) x.row.start)) ∈ visibleIdList x := by
      unfold visibleIdList
      apply List.mem_map.mpr
      refine ⟨i, ?_, rfl⟩
      have hi0 := Finset.mem_filter.mp hi
      apply List.mem_filter.mpr
      exact ⟨by simpa using hi0.1, by simpa using hi0.2⟩
    have hj' : classId (permWord ((F^[j]) y.row.start)) ∈ visibleIdList y := by
      unfold visibleIdList
      apply List.mem_map.mpr
      refine ⟨j, ?_, rfl⟩
      have hj0 := Finset.mem_filter.mp hj
      apply List.mem_filter.mpr
      exact ⟨by simpa using hj0.1, by simpa using hj0.2⟩
    have hid : classId (permWord ((F^[i]) x.row.start)) =
        classId (permWord ((F^[j]) y.row.start)) :=
      (classId_eq_iff_rClass _ _).mpr hclass.symm
    exact h hi' (hid ▸ hj')
  · intro h k hkx hky
    rcases List.mem_map.mp hkx with ⟨i, hi, hik⟩
    rcases List.mem_map.mp hky with ⟨j, hj, hjk⟩
    have hclass : rClass ((F^[i]) x.row.start) =
        rClass ((F^[j]) y.row.start) := by
      apply (classId_eq_iff_rClass _ _).mp
      rw [hik, hjk]
    apply h
    · apply Finset.mem_image.mpr
      have hi0 := List.mem_filter.mp hi
      exact ⟨i, Finset.mem_filter.mpr
        ⟨by simpa using hi0.1, by simpa using hi0.2⟩, rfl⟩
    · apply Finset.mem_image.mpr
      have hj0 := List.mem_filter.mp hj
      exact ⟨j, Finset.mem_filter.mpr
        ⟨by simpa using hj0.1, by simpa using hj0.2⟩, hclass.symm⟩

def mirrorDisjoint (x y : MirrorMarkedRow) : Prop :=
  x.block ≠ y.block ∧
    (x.visible &&& y.visible) = 0

instance (x y : MirrorMarkedRow) : Decidable (mirrorDisjoint x y) := by
  unfold mirrorDisjoint
  infer_instance

theorem mirrorDisjoint_encode_iff (x y : MarkedRow) :
    mirrorDisjoint (encode x) (encode y) ↔ MarkedDisjoint x y := by
  unfold mirrorDisjoint MarkedDisjoint
  simp only [encode, ne_eq, blockId_eq_iff_fBlock, Row.block,
    visibleBits_eq_bitMask, bitMask_land_eq_zero_iff,
    visibleIdList_disjoint_iff]

theorem mirrorDisjoint_ofRow_iff (x y : Row) :
    mirrorDisjoint (encode (.ofRow x)) (encode (.ofRow y)) ↔
      RowDisjoint x y := by
  rw [mirrorDisjoint_encode_iff]
  unfold MarkedDisjoint RowDisjoint
  simp only [MarkedRow.ofRow_visibleMask]
  rfl

/-! ## Precomputed successor tables -/

structure Buckets where
  full : Array (List MirrorMarkedRow)
  reset2 : Array (List MirrorMarkedRow)
  reset3 : Array (List MirrorMarkedRow)
  reset4 : Array (List MirrorMarkedRow)
  loop : Array (List MirrorMarkedRow)
  single1 : Array (List MirrorMarkedRow)
  single2 : Array (List MirrorMarkedRow)
  single3 : Array (List MirrorMarkedRow)
  double : Array (List MirrorMarkedRow)

private def emptyBucket : Array (List MirrorMarkedRow) :=
  Array.replicate 216 []

private def pushBucket (a : Array (List MirrorMarkedRow)) (code : Nat)
    (r : MirrorMarkedRow) : Array (List MirrorMarkedRow) :=
  a.set! code (r :: a[code]!)

def wordToPerm (w : W) : Perm6 :=
  if h : w.Perm (List.finRange 6) then
    let hlen : w.length = 6 := by simpa using h.length_eq
    let hnd : w.Nodup := h.nodup_iff.mpr (List.nodup_finRange 6)
    let hall : ∀ x : Fin 6, x ∈ w := by
      intro x
      exact h.mem_iff.mpr (by simp)
    (finCongr hlen).symm.trans (hnd.getEquivOfForallMemList w hall)
  else
    1

def allPermsList : List Perm6 := allWords.map wordToPerm

def buckets : Buckets := Id.run do
  let mut full := emptyBucket
  let mut reset2 := emptyBucket
  let mut reset3 := emptyBucket
  let mut reset4 := emptyBucket
  let mut loop := emptyBucket
  let mut single1 := emptyBucket
  let mut single2 := emptyBucket
  let mut single3 := emptyBucket
  let mut double := emptyBucket
  for p in allPermsList do
    for L in List.finRange 5 do
      for bits in allowedOmissionBits L do
        let r := mkMirror p L bits
        let code := alphaNatCode (permWord p)
        match mirrorKind r with
        | .full => full := pushBucket full code r
        | .reset 2 => reset2 := pushBucket reset2 code r
        | .reset 3 => reset3 := pushBucket reset3 code r
        | .reset 4 => reset4 := pushBucket reset4 code r
        | .loop => loop := pushBucket loop code r
        | .single 1 => single1 := pushBucket single1 code r
        | .single 2 => single2 := pushBucket single2 code r
        | .single 3 => single3 := pushBucket single3 code r
        | .double => double := pushBucket double code r
        | _ => pure ()
  return ⟨full, reset2, reset3, reset4, loop,
    single1, single2, single3, double⟩

def kindBucketWith (bs : Buckets) : Kind → Nat → List MirrorMarkedRow
  | .full, code => bs.full[code]!
  | .reset 2, code => bs.reset2[code]!
  | .reset 3, code => bs.reset3[code]!
  | .reset 4, code => bs.reset4[code]!
  | .loop, code => bs.loop[code]!
  | .single 1, code => bs.single1[code]!
  | .single 2, code => bs.single2[code]!
  | .single 3, code => bs.single3[code]!
  | .double, code => bs.double[code]!
  | _, _ => []

def kindBucket (k : Kind) (code : Nat) : List MirrorMarkedRow :=
  kindBucketWith buckets k code

def startRows (k : Kind) : List MirrorMarkedRow :=
  (List.finRange 5).flatMap fun L =>
    (allowedOmissionBits L).filterMap fun bits =>
      let r := mkMirror 1 L bits
      if mirrorKind r = k then some r else none

theorem bitsFinset_omittedBits (s : Finset (Fin 5)) :
    bitsFinset (omittedBits s) = s := by
  native_decide +revert

private def markedRowEquivDev : (Row × Finset (Fin 5)) ≃ MarkedRow where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.row, x.omitted)
  left_inv _ := rfl
  right_inv _ := rfl

local instance : Fintype MarkedRow :=
  Fintype.ofEquiv (Row × Finset (Fin 5)) markedRowEquivDev

local instance : Inhabited MarkedRow :=
  ⟨MarkedRow.ofRow (fullRow 1)⟩

theorem encode_mem_kindBucket (x : MarkedRow) (hx : Admissible x) :
    encode x ∈ kindBucket (modelKind x)
      (alphaNatCode (permWord x.row.start)) := by
  native_decide +revert

theorem encode_mem_startRows (x : MarkedRow) (hx : Admissible x)
    (hstart : x.row.start = 1) :
    encode x ∈ startRows (modelKind x) := by
  native_decide +revert

/-! ## Budget profiles -/

structure Tally where
  fulls : Nat := 0
  resets : Nat := 0
  weight : Nat := 0
  loops : Nat := 0
  single1 : Nat := 0
  single2 : Nat := 0
  single3 : Nat := 0
  double : Nat := 0
  deriving DecidableEq, Repr

def Tally.addKind (t : Tally) : Kind → Tally
  | .full => { t with fulls := t.fulls + 1 }
  | .reset w => { t with resets := t.resets + 1, weight := t.weight + w }
  | .loop => { t with loops := t.loops + 1 }
  | .single 1 => { t with single1 := t.single1 + 1 }
  | .single 2 => { t with single2 := t.single2 + 1 }
  | .single 3 => { t with single3 := t.single3 + 1 }
  | .double => { t with double := t.double + 1 }
  | _ => t

def modelTally : List MarkedRow → Tally
  | [] => {}
  | x :: xs => (modelTally xs).addKind (modelKind x)

def mirrorTally : List MirrorMarkedRow → Tally
  | [] => {}
  | x :: xs => (mirrorTally xs).addKind (mirrorKind x)

theorem mirrorTally_map_encode (xs : List MarkedRow)
    (hxs : ∀ x ∈ xs, Admissible x) :
    mirrorTally (xs.map encode) = modelTally xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, mirrorTally, modelTally]
      rw [mirrorKind_encode x (hxs x (by simp))]
      rw [ih (fun y hy => hxs y (by simp [hy]))]

def Supported (k : Kind) : Prop :=
  k = .full ∨ k = .reset 2 ∨ k = .reset 3 ∨ k = .reset 4 ∨
    k = .loop ∨ k = .single 1 ∨ k = .single 2 ∨ k = .single 3 ∨
    k = .double

instance (k : Kind) : Decidable (Supported k) := by
  unfold Supported
  infer_instance

theorem admissible_kind_supported (x : MarkedRow) (hx : Admissible x) :
    Supported (modelKind x) := by
  rcases x with ⟨⟨p, L⟩, s⟩
  have h := (show
      Admissible (⟨rowOfLength 1 L, s⟩ : MarkedRow) →
        Supported (modelKind ⟨rowOfLength 1 L, s⟩) by
      native_decide +revert)
  simpa [Admissible, MarkedRow.OmissionsInterior, MarkedRow.omissionRuns,
    MarkedRow.charge, Row.length, rowOfLength, modelKind, Supported] using h hx

structure Budget where
  fullNeed : Nat := 0
  resets : Nat := 0
  weight : Nat := 0
  loops : Nat := 0
  single1 : Nat := 0
  single2 : Nat := 0
  single3 : Nat := 0
  double : Nat := 0
  deriving DecidableEq, Repr

def Budget.done (b : Budget) : Bool :=
  b.fullNeed == 0 && b.resets == 0 && b.weight == 0 && b.loops == 0 &&
    b.single1 == 0 && b.single2 == 0 && b.single3 == 0 && b.double == 0

def Budget.consume (b : Budget) : Kind → Option Budget
  | .full => some { b with fullNeed := b.fullNeed - 1 }
  | .reset w =>
      if 0 < b.resets ∧ w ≤ b.weight then
        some { b with resets := b.resets - 1, weight := b.weight - w }
      else none
  | .loop =>
      if 0 < b.loops then some { b with loops := b.loops - 1 } else none
  | .single 1 =>
      if 0 < b.single1 then some { b with single1 := b.single1 - 1 } else none
  | .single 2 =>
      if 0 < b.single2 then some { b with single2 := b.single2 - 1 } else none
  | .single 3 =>
      if 0 < b.single3 then some { b with single3 := b.single3 - 1 } else none
  | .double =>
      if 0 < b.double then some { b with double := b.double - 1 } else none
  | _ => none

def Matches (b : Budget) (xs : List MirrorMarkedRow) : Prop :=
  let t := mirrorTally xs
  b.fullNeed ≤ t.fulls ∧
    b.resets = t.resets ∧ b.weight = t.weight ∧ b.loops = t.loops ∧
    b.single1 = t.single1 ∧ b.single2 = t.single2 ∧
    b.single3 = t.single3 ∧ b.double = t.double

instance (b : Budget) (xs : List MirrorMarkedRow) : Decidable (Matches b xs) := by
  unfold Matches
  infer_instance

theorem matches_nil_done {b : Budget} (h : Matches b []) :
    b.done = true := by
  rcases b with ⟨f, r, w, l, s1, s2, s3, d⟩
  simp [Matches, mirrorTally] at h
  simp [Budget.done, h]

theorem consume_of_matches_cons {b : Budget} {r : MirrorMarkedRow}
    {rs : List MirrorMarkedRow}
    (hsupported : Supported (mirrorKind r))
    (hmatch : Matches b (r :: rs)) :
    ∃ b', b.consume (mirrorKind r) = some b' ∧ Matches b' rs := by
  rcases b with ⟨f, nr, w, nl, s1, s2, s3, d⟩
  cases hk : mirrorKind r with
  | full =>
      refine ⟨⟨f - 1, nr, w, nl, s1, s2, s3, d⟩, ?_, ?_⟩
      · simp [Budget.consume, hk]
      · simp [Matches, mirrorTally, hk, Tally.addKind] at hmatch ⊢
        omega
  | reset weight =>
      have hw : weight = 2 ∨ weight = 3 ∨ weight = 4 := by
        simpa [Supported, hk] using hsupported
      rcases hw with rfl | rfl | rfl <;>
        simp [Matches, mirrorTally, hk, Tally.addKind, Budget.consume] at hmatch ⊢ <;>
        omega
  | loop =>
      simp [Matches, mirrorTally, hk, Tally.addKind, Budget.consume] at hmatch ⊢
      omega
  | single charge =>
      have hc : charge = 1 ∨ charge = 2 ∨ charge = 3 := by
        simpa [Supported, hk] using hsupported
      rcases hc with rfl | rfl | rfl <;>
        simp [Matches, mirrorTally, hk, Tally.addKind, Budget.consume] at hmatch ⊢ <;>
        omega
  | double =>
      simp [Matches, mirrorTally, hk, Tally.addKind, Budget.consume] at hmatch ⊢
      omega
  | invalid =>
      simp [Supported, hk] at hsupported

/-! ## Shared-prefix threshold search -/

def availableKinds : List Kind :=
  [.full, .reset 2, .reset 3, .reset 4, .loop,
    .single 1, .single 2, .single 3, .double]

def candidateRows (b : Budget) (code : Nat) : List MirrorMarkedRow :=
  availableKinds.flatMap fun k =>
    if (b.consume k).isSome then kindBucket k code else []

def candidateRowsWith (bs : Buckets) (b : Budget) (code : Nat) :
    List MirrorMarkedRow :=
  availableKinds.flatMap fun k =>
    if (b.consume k).isSome then kindBucketWith bs k code else []

def startCandidateRows (b : Budget) : List MirrorMarkedRow :=
  availableKinds.flatMap fun k =>
    if (b.consume k).isSome then startRows k else []

theorem supported_mem_availableKinds {k : Kind} (h : Supported k) :
    k ∈ availableKinds := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [availableKinds]

theorem mem_candidateRows_of_consume {b b' : Budget} {code : Nat}
    {r : MirrorMarkedRow}
    (hmem : r ∈ kindBucket (mirrorKind r) code)
    (hsupported : Supported (mirrorKind r))
    (hconsume : b.consume (mirrorKind r) = some b') :
    r ∈ candidateRows b code := by
  apply List.mem_flatMap.mpr
  refine ⟨mirrorKind r, supported_mem_availableKinds hsupported, ?_⟩
  simp [hconsume, hmem]

theorem mem_startCandidateRows_of_consume {b b' : Budget}
    {r : MirrorMarkedRow}
    (hmem : r ∈ startRows (mirrorKind r))
    (hsupported : Supported (mirrorKind r))
    (hconsume : b.consume (mirrorKind r) = some b') :
    r ∈ startCandidateRows b := by
  apply List.mem_flatMap.mpr
  refine ⟨mirrorKind r, supported_mem_availableKinds hsupported, ?_⟩
  simp [hconsume, hmem]

def blockBit (r : MirrorMarkedRow) : Nat := 1 <<< r.block

def searchAux : Nat → Nat → Budget → Nat → Nat → Bool
  | 0, _, b, _, _ => b.done
  | fuel + 1, curBeta, b, usedBlocks, usedClasses =>
      if b.done then true
      else
        (candidateRows b curBeta).any fun r =>
          if (usedBlocks &&& blockBit r) == 0 &&
              (usedClasses &&& r.visible) == 0 then
            match b.consume (mirrorKind r) with
            | some b' =>
                searchAux fuel r.beta b'
                  (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
            | none => false
          else false

def search : Nat → Budget → Bool
  | 0, b => b.done
  | fuel + 1, b =>
      if b.done then true
      else
        (startCandidateRows b).any fun r =>
          match b.consume (mirrorKind r) with
          | some b' =>
              searchAux fuel r.beta b' (blockBit r) r.visible
          | none => false

def BucketChain : Nat → List MirrorMarkedRow → Prop
  | _, [] => True
  | code, r :: rs =>
      r ∈ kindBucket (mirrorKind r) code ∧ BucketChain r.beta rs

def Fresh : Nat → Nat → List MirrorMarkedRow → Prop
  | _, _, [] => True
  | usedBlocks, usedClasses, r :: rs =>
      (usedBlocks &&& blockBit r) = 0 ∧
      (usedClasses &&& r.visible) = 0 ∧
      Fresh (usedBlocks ||| blockBit r) (usedClasses ||| r.visible) rs

def AllSupported (xs : List MirrorMarkedRow) : Prop :=
  ∀ r ∈ xs, Supported (mirrorKind r)

theorem lor_land_right (a b c : Nat) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide

theorem blockBit_land_eq_zero_iff (r s : MirrorMarkedRow) :
    blockBit r &&& blockBit s = 0 ↔ r.block ≠ s.block := by
  constructor
  · intro hzero heq
    have ht := congrArg (fun n => n.testBit r.block) hzero
    simp [blockBit, heq] at ht
  · intro hne
    apply Nat.zero_of_testBit_eq_false
    intro i
    simp only [Nat.testBit_land, blockBit, testBit_one_shift]
    by_cases hir : i = r.block
    · simp [hir, hne]
    · simp [hir]

private theorem fresh_add {usedBlocks usedClasses : Nat}
    {r : MirrorMarkedRow} {rs : List MirrorMarkedRow}
    (hfresh : Fresh usedBlocks usedClasses rs)
    (hdis : ∀ s ∈ rs, mirrorDisjoint r s) :
    Fresh (usedBlocks ||| blockBit r) (usedClasses ||| r.visible) rs := by
  induction rs generalizing usedBlocks usedClasses with
  | nil => simp [Fresh]
  | cons s ss ih =>
      rcases hfresh with ⟨hblock, hvisible, htail⟩
      have hrs := hdis s (by simp)
      have hblock' : (usedBlocks ||| blockBit r) &&& blockBit s = 0 := by
        rw [lor_land_right, hblock,
          (blockBit_land_eq_zero_iff r s).mpr hrs.1]
        rfl
      have hvisible' : (usedClasses ||| r.visible) &&& s.visible = 0 := by
        rw [lor_land_right, hvisible, hrs.2]
        rfl
      refine ⟨hblock', hvisible', ?_⟩
      have hi := ih htail (fun z hz => hdis z (by simp [hz]))
      convert hi using 1 <;> ac_rfl

theorem fresh_zero_of_pairwise (xs : List MirrorMarkedRow)
    (hpair : xs.Pairwise mirrorDisjoint) :
    Fresh 0 0 xs := by
  induction xs with
  | nil => simp [Fresh]
  | cons r rs ih =>
      rw [List.pairwise_cons] at hpair
      refine ⟨by simp [blockBit], by simp, ?_⟩
      exact fresh_add (ih hpair.2) hpair.1

theorem searchAux_complete
    (xs : List MirrorMarkedRow) (fuel curBeta : Nat) (b : Budget)
    (usedBlocks usedClasses : Nat)
    (hchain : BucketChain curBeta xs)
    (hfresh : Fresh usedBlocks usedClasses xs)
    (hsupported : AllSupported xs)
    (hmatch : Matches b xs)
    (hlen : xs.length ≤ fuel) :
    searchAux fuel curBeta b usedBlocks usedClasses = true := by
  induction xs generalizing fuel curBeta b usedBlocks usedClasses with
  | nil =>
      have hdone := matches_nil_done hmatch
      cases fuel <;> simp [searchAux, hdone]
  | cons r rs ih =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          by_cases hdone : b.done = true
          · simp [searchAux, hdone]
          · have hdoneFalse : b.done = false := by
              cases h : b.done <;> simp_all
            rcases hchain with ⟨hbucket, hchainTail⟩
            rcases hfresh with ⟨hblock, hvisible, hfreshTail⟩
            have hrSupported : Supported (mirrorKind r) :=
              hsupported r (by simp)
            rcases consume_of_matches_cons hrSupported hmatch with
              ⟨b', hconsume, hmatchTail⟩
            have hcand : r ∈ candidateRows b curBeta :=
              mem_candidateRows_of_consume hbucket hrSupported hconsume
            have hrec : searchAux fuel r.beta b'
                (usedBlocks ||| blockBit r) (usedClasses ||| r.visible) = true :=
              ih fuel r.beta b' (usedBlocks ||| blockBit r)
                (usedClasses ||| r.visible) hchainTail hfreshTail
                (fun s hs => hsupported s (by simp [hs])) hmatchTail (by
                  simpa using hlen)
            simp only [searchAux, hdoneFalse, Bool.false_eq_true, ↓reduceIte,
              List.any_eq_true]
            refine ⟨r, hcand, ?_⟩
            simp [hblock, hvisible, hconsume, hrec]

theorem search_complete_mirror
    (r : MirrorMarkedRow) (rs : List MirrorMarkedRow) (fuel : Nat) (b : Budget)
    (hstart : r ∈ startRows (mirrorKind r))
    (hchain : BucketChain r.beta rs)
    (hfresh : Fresh 0 0 (r :: rs))
    (hsupported : AllSupported (r :: rs))
    (hmatch : Matches b (r :: rs))
    (hlen : (r :: rs).length ≤ fuel + 1) :
    search (fuel + 1) b = true := by
  by_cases hdone : b.done = true
  · simp [search, hdone]
  · have hdoneFalse : b.done = false := by
      cases h : b.done <;> simp_all
    rcases hfresh with ⟨_hblock, _hvisible, hfreshTail⟩
    have hrSupported : Supported (mirrorKind r) :=
      hsupported r (by simp)
    rcases consume_of_matches_cons hrSupported hmatch with
      ⟨b', hconsume, hmatchTail⟩
    have hcand : r ∈ startCandidateRows b :=
      mem_startCandidateRows_of_consume hstart hrSupported hconsume
    have hrec : searchAux fuel r.beta b' (blockBit r) r.visible = true :=
      searchAux_complete rs fuel r.beta b' (blockBit r) r.visible
        hchain (by simpa using hfreshTail)
        (fun s hs => hsupported s (by simp [hs]))
        hmatchTail (by simpa using hlen)
    simp only [search, hdoneFalse, Bool.false_eq_true, ↓reduceIte,
      List.any_eq_true]
    exact ⟨r, hcand, by simp [hconsume, hrec]⟩

def ModelMatches (b : Budget) (xs : List MarkedRow) : Prop :=
  let t := modelTally xs
  b.fullNeed ≤ t.fulls ∧
    b.resets = t.resets ∧ b.weight = t.weight ∧ b.loops = t.loops ∧
    b.single1 = t.single1 ∧ b.single2 = t.single2 ∧
    b.single3 = t.single3 ∧ b.double = t.double

instance (b : Budget) (xs : List MarkedRow) : Decidable (ModelMatches b xs) := by
  unfold ModelMatches
  infer_instance

theorem matches_map_encode (b : Budget) (xs : List MarkedRow)
    (hadm : ∀ x ∈ xs, Admissible x) :
    Matches b (xs.map encode) ↔ ModelMatches b xs := by
  unfold Matches ModelMatches
  rw [mirrorTally_map_encode xs hadm]

theorem supported_map_encode (xs : List MarkedRow)
    (hadm : ∀ x ∈ xs, Admissible x) :
    AllSupported (xs.map encode) := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
  rw [mirrorKind_encode x (hadm x hx)]
  exact admissible_kind_supported x (hadm x hx)

theorem bucketChain_map_encode (x : MarkedRow) (xs : List MarkedRow)
    (hadm : ∀ y ∈ xs, Admissible y)
    (hchain : (x :: xs).IsChain MarkedCompatible) :
    BucketChain (encode x).beta (xs.map encode) := by
  induction xs generalizing x with
  | nil => simp [BucketChain]
  | cons y ys ih =>
      rw [List.isChain_cons_cons] at hchain
      refine ⟨?_, ih y (fun z hz => hadm z (by simp [hz])) hchain.2⟩
      have hcode :
          (encode x).beta = alphaNatCode (permWord y.row.start) := by
        exact (beta_alpha_code_iff x.row y.row).mpr hchain.1
      rw [hcode]
      have hy : Admissible y := hadm y (by simp)
      rw [mirrorKind_encode y hy]
      exact encode_mem_kindBucket y hy

theorem normalized_search_complete
    (rows : List MarkedRow) (fuel : Nat) (b : Budget)
    (hadm : ∀ x ∈ rows, Admissible x)
    (hchain : rows.IsChain MarkedCompatible)
    (hpair : rows.Pairwise MarkedDisjoint)
    (hfirst : rows ≠ [] → rows.head!.row.start = 1)
    (hmatch : ModelMatches b rows)
    (hlen : rows.length ≤ fuel) :
    search fuel b = true := by
  cases rows with
  | nil =>
      have hm : Matches b [] :=
        (matches_map_encode b [] (by simp)).mpr hmatch
      have hd := matches_nil_done hm
      cases fuel <;> simp [search, hd]
  | cons x xs =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hx : Admissible x := hadm x (by simp)
          have hstart : encode x ∈ startRows (mirrorKind (encode x)) := by
            rw [mirrorKind_encode x hx]
            apply encode_mem_startRows x hx
            simpa using hfirst (by simp)
          have hchain' : BucketChain (encode x).beta (xs.map encode) :=
            bucketChain_map_encode x xs
              (fun y hy => hadm y (by simp [hy])) hchain
          have hpair' : (List.map encode (x :: xs)).Pairwise mirrorDisjoint := by
            apply List.pairwise_map.mpr
            exact hpair.imp (by
              intro a b hab
              exact (mirrorDisjoint_encode_iff a b).mpr hab)
          have hfresh : Fresh 0 0 (encode x :: xs.map encode) := by
            apply fresh_zero_of_pairwise
            simpa using hpair'
          apply search_complete_mirror (encode x) (xs.map encode) fuel b hstart
            hchain' hfresh
          · simpa using supported_map_encode (x :: xs) hadm
          · apply (matches_map_encode b (x :: xs) hadm).mpr hmatch
          · simpa using hlen

/-- Consumer-facing completeness/emptiness schema.  This is the theorem used
by every capacity fact: a false reflected search refutes a normalized model
trail with the same exact non-full profile and full-row threshold. -/
theorem no_normalized_trail_of_mirror_empty
    (fuel : Nat) (b : Budget) (hempty : search fuel b = false)
    (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x)
    (hchain : rows.IsChain MarkedCompatible)
    (hpair : rows.Pairwise MarkedDisjoint)
    (hfirst : rows ≠ [] → rows.head!.row.start = 1)
    (hmatch : ModelMatches b rows)
    (hlen : rows.length ≤ fuel) : False := by
  have htrue := normalized_search_complete rows fuel b hadm hchain hpair
    hfirst hmatch hlen
  rw [hempty] at htrue
  contradiction

/-! ## Relabelling closure for marked trails -/

def relabelMarkedRow (σ : Perm6) (x : MarkedRow) : MarkedRow where
  row := relabelRow σ x.row
  omitted := x.omitted

@[simp] theorem relabelMarkedRow_row (σ : Perm6) (x : MarkedRow) :
    (relabelMarkedRow σ x).row = relabelRow σ x.row := rfl

@[simp] theorem relabelMarkedRow_omitted (σ : Perm6) (x : MarkedRow) :
    (relabelMarkedRow σ x).omitted = x.omitted := rfl

@[simp] theorem relabelMarkedRow_charge (σ : Perm6) (x : MarkedRow) :
    (relabelMarkedRow σ x).charge = x.charge := rfl

@[simp] theorem relabelMarkedRow_runs (σ : Perm6) (x : MarkedRow) :
    (relabelMarkedRow σ x).omissionRuns = x.omissionRuns := rfl

@[simp] theorem relabelMarkedRow_kind (σ : Perm6) (x : MarkedRow) :
    modelKind (relabelMarkedRow σ x) = modelKind x := rfl

theorem admissible_relabel_iff (σ : Perm6) (x : MarkedRow) :
    Admissible (relabelMarkedRow σ x) ↔ Admissible x := by
  rcases x with ⟨⟨p, L⟩, s⟩
  rfl

theorem markedVisibleMask_relabel (σ : Perm6) (x : MarkedRow) :
    x.visibleMask.map
        (Finset.mapEmbedding (relabelPerm σ).toEmbedding).toEmbedding =
      (relabelMarkedRow σ x).visibleMask := by
  ext C
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply, MarkedRow.visibleMask, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range, relabelMarkedRow_row,
    relabelRow_length, relabelMarkedRow_omitted]
  constructor
  · rintro ⟨D, ⟨i, ⟨hi, homit⟩, rfl⟩, rfl⟩
    refine ⟨i, ⟨by simpa using hi, homit⟩, ?_⟩
    change rClass ((F^[i]) (relabelPerm σ x.row.start)) =
      (rClass ((F^[i]) x.row.start)).map (relabelPerm σ).toEmbedding
    rw [← relabelPerm_F_iterate, ← rClass_relabel]
  · rintro ⟨i, ⟨hi, homit⟩, hC⟩
    refine ⟨rClass ((F^[i]) x.row.start), ⟨i, ⟨by simpa using hi, homit⟩, rfl⟩, ?_⟩
    rw [rClass_relabel, relabelPerm_F_iterate]
    exact hC

theorem MarkedCompatible_relabel_iff (σ : Perm6) (x y : MarkedRow) :
    MarkedCompatible (relabelMarkedRow σ x) (relabelMarkedRow σ y) ↔
      MarkedCompatible x y := by
  exact RowCompatible_relabel_iff σ x.row y.row

theorem MarkedDisjoint_relabel_iff (σ : Perm6) (x y : MarkedRow) :
    MarkedDisjoint (relabelMarkedRow σ x) (relabelMarkedRow σ y) ↔
      MarkedDisjoint x y := by
  unfold MarkedDisjoint
  change (relabelRow σ x.row).block ≠ (relabelRow σ y.row).block ∧
      Disjoint (relabelMarkedRow σ x).visibleMask
        (relabelMarkedRow σ y).visibleMask ↔
    x.row.block ≠ y.row.block ∧ Disjoint x.visibleMask y.visibleMask
  rw [← rowBlock_relabel σ x.row, ← rowBlock_relabel σ y.row,
    ← markedVisibleMask_relabel σ x, ← markedVisibleMask_relabel σ y,
    (Finset.map_injective (relabelPerm σ).toEmbedding).ne_iff,
    Finset.disjoint_map]

theorem markedChain_map_relabel_iff (σ : Perm6) (rows : List MarkedRow) :
    (rows.map (relabelMarkedRow σ)).IsChain MarkedCompatible ↔
      rows.IsChain MarkedCompatible := by
  constructor
  · intro h
    exact (List.isChain_map (relabelMarkedRow σ)).mp h |>.imp
      (fun _ _ hxy => (MarkedCompatible_relabel_iff σ _ _).mp hxy)
  · intro h
    exact (List.isChain_map (relabelMarkedRow σ)).mpr
      (h.imp fun _ _ hxy => (MarkedCompatible_relabel_iff σ _ _).mpr hxy)

theorem markedPairwise_map_relabel_iff (σ : Perm6) (rows : List MarkedRow) :
    (rows.map (relabelMarkedRow σ)).Pairwise MarkedDisjoint ↔
      rows.Pairwise MarkedDisjoint := by
  constructor
  · intro h
    exact (List.pairwise_map.mp h).imp
      (fun {a b} hxy => (MarkedDisjoint_relabel_iff σ a b).mp hxy)
  · intro h
    exact List.pairwise_map.mpr
      (h.imp fun {a b} hxy => (MarkedDisjoint_relabel_iff σ a b).mpr hxy)

theorem modelTally_map_relabel (σ : Perm6) (rows : List MarkedRow) :
    modelTally (rows.map (relabelMarkedRow σ)) = modelTally rows := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, modelTally, relabelMarkedRow_kind, ih]

theorem modelMatches_map_relabel_iff (σ : Perm6) (b : Budget)
    (rows : List MarkedRow) :
    ModelMatches b (rows.map (relabelMarkedRow σ)) ↔ ModelMatches b rows := by
  unfold ModelMatches
  rw [modelTally_map_relabel]

/-- Universal form of the completeness theorem.  Simultaneous symbol
relabeling normalizes the first row, while preserving marked visibility,
charge, compatibility, and disjointness. -/
theorem no_trail_of_mirror_empty
    (fuel : Nat) (b : Budget) (hempty : search fuel b = false)
    (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x)
    (hchain : rows.IsChain MarkedCompatible)
    (hpair : rows.Pairwise MarkedDisjoint)
    (hmatch : ModelMatches b rows)
    (hlen : rows.length ≤ fuel) : False := by
  cases rows with
  | nil =>
      exact no_normalized_trail_of_mirror_empty fuel b hempty [] (by simp)
        (by simp) (by simp) (by simp) hmatch hlen
  | cons x xs =>
      let normalized := (x :: xs).map (relabelMarkedRow x.row.start.symm)
      have hadm' : ∀ y ∈ normalized, Admissible y := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact (admissible_relabel_iff _ z).mpr (hadm z hz)
      have hchain' : normalized.IsChain MarkedCompatible :=
        (markedChain_map_relabel_iff _ _).mpr hchain
      have hpair' : normalized.Pairwise MarkedDisjoint :=
        (markedPairwise_map_relabel_iff _ _).mpr hpair
      have hfirst' : normalized ≠ [] →
          normalized.head!.row.start = 1 := by
        intro _
        change (relabelPerm x.row.start.symm x.row.start) = 1
        exact relabelPerm_self_symm x.row.start
      have hmatch' : ModelMatches b normalized :=
        (modelMatches_map_relabel_iff _ b _).mpr hmatch
      have hlen' : normalized.length ≤ fuel := by simpa [normalized] using hlen
      exact no_normalized_trail_of_mirror_empty fuel b hempty normalized
        hadm' hchain' hpair' hfirst' hmatch' hlen'

/-! ## Uniform fuel bound at charge at most twenty -/

theorem visible_card_add_charge (x : MarkedRow) (hx : Admissible x) :
    x.visibleMask.card + x.charge = 5 := by
  native_decide +revert

def visibleUnion : List MarkedRow → Finset (Finset Perm6)
  | [] => ∅
  | x :: xs => x.visibleMask ∪ visibleUnion xs

theorem mem_visibleUnion {C : Finset Perm6} {xs : List MarkedRow} :
    C ∈ visibleUnion xs ↔ ∃ x ∈ xs, C ∈ x.visibleMask := by
  induction xs with
  | nil => simp [visibleUnion]
  | cons x xs ih =>
      simp [visibleUnion, ih, or_comm, or_left_comm]

theorem visibleUnion_subset_allRClasses (xs : List MarkedRow) :
    visibleUnion xs ⊆ allRClasses := by
  intro C hC
  rcases mem_visibleUnion.mp hC with ⟨x, _hx, hCx⟩
  rcases Finset.mem_image.mp hCx with ⟨i, _hi, rfl⟩
  simp [allRClasses]

private theorem head_visible_disjoint_union {x : MarkedRow} {xs : List MarkedRow}
    (h : ∀ y ∈ xs, MarkedDisjoint x y) :
    Disjoint x.visibleMask (visibleUnion xs) := by
  rw [Finset.disjoint_left]
  intro C hCx hCU
  rcases mem_visibleUnion.mp hCU with ⟨y, hy, hCy⟩
  exact (Finset.disjoint_left.mp (h y hy).2) hCx hCy

theorem visibleUnion_card_eq_sum (xs : List MarkedRow)
    (hpair : xs.Pairwise MarkedDisjoint) :
    (visibleUnion xs).card = (xs.map fun x => x.visibleMask.card).sum := by
  induction xs with
  | nil => simp [visibleUnion]
  | cons x xs ih =>
      rw [List.pairwise_cons] at hpair
      simp only [visibleUnion, List.map_cons, List.sum_cons]
      rw [Finset.card_union_of_disjoint (head_visible_disjoint_union hpair.1),
        ih hpair.2]

theorem visible_sum_add_charge_sum (xs : List MarkedRow)
    (hadm : ∀ x ∈ xs, Admissible x) :
    (xs.map fun x => x.visibleMask.card).sum +
        (xs.map MarkedRow.charge).sum =
      5 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := visible_card_add_charge x (hadm x (by simp))
      have htail := ih (fun y hy => hadm y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- All searches in the capacity layer have total charge at most twenty.
Pairwise visible-class disjointness then forces at most 28 rows, so fuel 30
is uniformly sufficient. -/
theorem markedTrail_length_le_30 (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x)
    (hpair : rows.Pairwise MarkedDisjoint)
    (hcharge : (rows.map MarkedRow.charge).sum ≤ 20) :
    rows.length ≤ 30 := by
  have hunion :
      (visibleUnion rows).card =
        (rows.map fun x => x.visibleMask.card).sum :=
    visibleUnion_card_eq_sum rows hpair
  have hcard : (visibleUnion rows).card ≤ 120 := by
    calc
      (visibleUnion rows).card ≤ allRClasses.card :=
        Finset.card_le_card (visibleUnion_subset_allRClasses rows)
      _ = 120 := number_of_rClasses
  have hsum : (rows.map fun x => x.visibleMask.card).sum ≤ 120 := by
    rw [← hunion]
    exact hcard
  have heq := visible_sum_add_charge_sum rows hadm
  omega

/-! ## Completeness smoke test -/

def smokeBudget : Budget := { fullNeed := 5 }

theorem smoke_search_empty : search 30 smokeBudget = false := by
  native_decide

theorem smoke_no_five_full_model_rows
    (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x)
    (hchain : rows.IsChain MarkedCompatible)
    (hpair : rows.Pairwise MarkedDisjoint)
    (hprofile : ModelMatches smokeBudget rows)
    (hlen : rows.length ≤ 30) : False :=
  no_trail_of_mirror_empty 30 smokeBudget smoke_search_empty rows
    hadm hchain hpair hprofile hlen

/-! ## Exact witness extraction

Upper bounds use `search`; witnesses use a short-circuiting exact finder.
The latter is deliberately separate so an achieved threshold cannot consume
extra full rows while waiting for another budget kind.
-/

def Budget.consumeExact (b : Budget) : Kind → Option Budget
  | .full =>
      if 0 < b.fullNeed then some { b with fullNeed := b.fullNeed - 1 } else none
  | k => b.consume k

def exactCandidateRows (b : Budget) (code : Nat) : List MirrorMarkedRow :=
  availableKinds.flatMap fun k =>
    if (b.consumeExact k).isSome then kindBucket k code else []

def exactStartCandidateRows (b : Budget) : List MirrorMarkedRow :=
  availableKinds.flatMap fun k =>
    if (b.consumeExact k).isSome then startRows k else []

def firstSome {α β : Type*} : List α → (α → Option β) → Option β
  | [], _ => none
  | x :: xs, f =>
      match f x with
      | some y => some y
      | none => firstSome xs f

def findExactAux : Nat → Nat → Budget → Nat → Nat →
    Option (List MirrorMarkedRow)
  | 0, _, b, _, _ => if b.done then some [] else none
  | fuel + 1, curBeta, b, usedBlocks, usedClasses =>
      if b.done then some []
      else
        firstSome (exactCandidateRows b curBeta) fun r =>
          if (usedBlocks &&& blockBit r) == 0 &&
              (usedClasses &&& r.visible) == 0 then
            match b.consumeExact (mirrorKind r) with
            | some b' =>
                match findExactAux fuel r.beta b'
                    (usedBlocks ||| blockBit r) (usedClasses ||| r.visible) with
                | some rs => some (r :: rs)
                | none => none
            | none => none
          else none

def findExact : Nat → Budget → Option (List MirrorMarkedRow)
  | 0, b => if b.done then some [] else none
  | fuel + 1, b =>
      if b.done then some []
      else
        firstSome (exactStartCandidateRows b) fun r =>
          match b.consumeExact (mirrorKind r) with
          | some b' =>
              match findExactAux fuel r.beta b' (blockBit r) r.visible with
              | some rs => some (r :: rs)
              | none => none
          | none => none

def decodedWitness (fuel : Nat) (b : Budget) : List MarkedRow :=
  ((findExact fuel b).getD []).map decode

def ModelTrail (rows : List MarkedRow) : Prop :=
  (∀ x ∈ rows, Admissible x) ∧
    rows.IsChain MarkedCompatible ∧ rows.Pairwise MarkedDisjoint

instance (rows : List MarkedRow) : Decidable (ModelTrail rows) := by
  unfold ModelTrail
  infer_instance

def smokeWitnessBudget : Budget := { fullNeed := 4 }

theorem smoke_witness_checked :
    ModelTrail (decodedWitness 30 smokeWitnessBudget) ∧
      ModelMatches smokeWitnessBudget (decodedWitness 30 smokeWitnessBudget) := by
  native_decide

/-! ## Capacity-pruned search

The table search uses one additional safe lower bound.  A full row needs five
new visible classes; the exact non-full budgets have similarly fixed visible
requirements.  Since a pairwise-disjoint model trail uses at most the 120
rotation classes, a branch whose consumed classes plus required future classes
exceeds 120 is impossible.  The proof below keeps this pruning inside the same
model-to-enumeration completeness chain.
-/

def kindVisible : Kind → Nat
  | .full => 5
  | .reset w => 5 - w
  | .loop => 4
  | .single c => 5 - c
  | .double => 3
  | .invalid => 0

def mirrorVisibleSum : List MirrorMarkedRow → Nat
  | [] => 0
  | r :: rs => kindVisible (mirrorKind r) + mirrorVisibleSum rs

def Tally.visibleTotal (t : Tally) : Nat :=
  5 * t.fulls + (5 * t.resets - t.weight) + 4 * t.loops +
    4 * t.single1 + 3 * t.single2 + 2 * t.single3 + 3 * t.double

def Budget.requiredVisible (b : Budget) : Nat :=
  5 * b.fullNeed + (5 * b.resets - b.weight) + 4 * b.loops +
    4 * b.single1 + 3 * b.single2 + 2 * b.single3 + 3 * b.double

theorem visibleTotal_addKind (t : Tally) {k : Kind} (hk : Supported k)
    (ht : t.weight ≤ 5 * t.resets) :
    (t.addKind k).visibleTotal = t.visibleTotal + kindVisible k := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Tally.visibleTotal, Tally.addKind, kindVisible] <;> omega

theorem mirrorTally_weight_le (xs : List MirrorMarkedRow)
    (hsupported : AllSupported xs) :
    (mirrorTally xs).weight ≤ 5 * (mirrorTally xs).resets := by
  induction xs with
  | nil => simp [mirrorTally]
  | cons r rs ih =>
      have hr := hsupported r (by simp)
      have hrs : AllSupported rs := fun s hs => hsupported s (by simp [hs])
      have htail := ih hrs
      simp only [mirrorTally]
      rcases hr with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;>
        simp [Tally.addKind] <;> omega

theorem mirrorVisibleSum_eq_tally (xs : List MirrorMarkedRow)
    (hsupported : AllSupported xs) :
    mirrorVisibleSum xs = (mirrorTally xs).visibleTotal := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
      have hr := hsupported r (by simp)
      have hrs : AllSupported rs := fun s hs => hsupported s (by simp [hs])
      simp only [mirrorVisibleSum, mirrorTally]
      rw [visibleTotal_addKind _ hr (mirrorTally_weight_le rs hrs),
        ih hrs, Nat.add_comm]

theorem requiredVisible_le_of_matches {b : Budget} {xs : List MirrorMarkedRow}
    (hsupported : AllSupported xs) (hmatch : Matches b xs) :
    b.requiredVisible ≤ mirrorVisibleSum xs := by
  rw [mirrorVisibleSum_eq_tally xs hsupported]
  rcases hmatch with ⟨hf, hr, hw, hl, hs1, hs2, hs3, hd⟩
  simp [Budget.requiredVisible, Tally.visibleTotal, hr, hw, hl, hs1, hs2, hs3, hd]
  omega

theorem visible_card_eq_kindVisible (x : MarkedRow) (hx : Admissible x) :
    x.visibleMask.card = kindVisible (modelKind x) := by
  native_decide +revert

theorem mirrorVisibleSum_map_encode (xs : List MarkedRow)
    (hadm : ∀ x ∈ xs, Admissible x) :
    mirrorVisibleSum (xs.map encode) =
      (xs.map fun x => x.visibleMask.card).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := hadm x (by simp)
      simp only [List.map_cons, mirrorVisibleSum, List.sum_cons]
      rw [mirrorKind_encode x hx, visible_card_eq_kindVisible x hx,
        ih (fun y hy => hadm y (by simp [hy]))]

theorem visible_card_sum_le_120 (xs : List MarkedRow)
    (hpair : xs.Pairwise MarkedDisjoint) :
    (xs.map fun x => x.visibleMask.card).sum ≤ 120 := by
  rw [← visibleUnion_card_eq_sum xs hpair]
  calc
    (visibleUnion xs).card ≤ allRClasses.card :=
      Finset.card_le_card (visibleUnion_subset_allRClasses xs)
    _ = 120 := number_of_rClasses

def fastSearchAux : Nat → Nat → Budget → Nat → Nat → Nat → Bool
  | 0, _, b, _, _, _ => b.done
  | fuel + 1, curBeta, b, usedBlocks, usedClasses, usedVisible =>
      if b.done then true
      else if usedVisible + b.requiredVisible ≤ 120 then
        (candidateRows b curBeta).any fun r =>
          if (usedBlocks &&& blockBit r) == 0 &&
              (usedClasses &&& r.visible) == 0 then
            match b.consume (mirrorKind r) with
            | some b' =>
                fastSearchAux fuel r.beta b'
                  (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
                  (usedVisible + kindVisible (mirrorKind r))
            | none => false
          else false
      else false

def fastSearch : Nat → Budget → Bool
  | 0, b => b.done
  | fuel + 1, b =>
      if b.done then true
      else if b.requiredVisible ≤ 120 then
        (startCandidateRows b).any fun r =>
          match b.consume (mirrorKind r) with
          | some b' =>
              fastSearchAux fuel r.beta b' (blockBit r) r.visible
                (kindVisible (mirrorKind r))
          | none => false
      else false

theorem fastSearchAux_complete
    (xs : List MirrorMarkedRow) (fuel curBeta : Nat) (b : Budget)
    (usedBlocks usedClasses usedVisible : Nat)
    (hchain : BucketChain curBeta xs)
    (hfresh : Fresh usedBlocks usedClasses xs)
    (hsupported : AllSupported xs)
    (hmatch : Matches b xs)
    (hlen : xs.length ≤ fuel)
    (hcapacity : usedVisible + mirrorVisibleSum xs ≤ 120) :
    fastSearchAux fuel curBeta b usedBlocks usedClasses usedVisible = true := by
  induction xs generalizing fuel curBeta b usedBlocks usedClasses usedVisible with
  | nil =>
      have hdone := matches_nil_done hmatch
      cases fuel <;> simp [fastSearchAux, hdone]
  | cons r rs ih =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          by_cases hdone : b.done = true
          · simp [fastSearchAux, hdone]
          · have hdoneFalse : b.done = false := by
              cases h : b.done <;> simp_all
            have hrequired :
                usedVisible + b.requiredVisible ≤ 120 := by
              have hle := requiredVisible_le_of_matches hsupported hmatch
              omega
            rcases hchain with ⟨hbucket, hchainTail⟩
            rcases hfresh with ⟨hblock, hvisible, hfreshTail⟩
            have hrSupported : Supported (mirrorKind r) :=
              hsupported r (by simp)
            rcases consume_of_matches_cons hrSupported hmatch with
              ⟨b', hconsume, hmatchTail⟩
            have hcand : r ∈ candidateRows b curBeta :=
              mem_candidateRows_of_consume hbucket hrSupported hconsume
            have hcapacityTail :
                usedVisible + kindVisible (mirrorKind r) +
                    mirrorVisibleSum rs ≤ 120 := by
              simpa [mirrorVisibleSum, Nat.add_assoc] using hcapacity
            have hrec : fastSearchAux fuel r.beta b'
                (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
                (usedVisible + kindVisible (mirrorKind r)) = true :=
              ih fuel r.beta b' (usedBlocks ||| blockBit r)
                (usedClasses ||| r.visible)
                (usedVisible + kindVisible (mirrorKind r))
                hchainTail hfreshTail
                (fun s hs => hsupported s (by simp [hs])) hmatchTail (by
                  simpa using hlen) hcapacityTail
            simp only [fastSearchAux, hdoneFalse, Bool.false_eq_true, ↓reduceIte,
              hrequired, List.any_eq_true]
            exact ⟨r, hcand, by simp [hblock, hvisible, hconsume, hrec]⟩

theorem fastSearch_complete_mirror
    (r : MirrorMarkedRow) (rs : List MirrorMarkedRow) (fuel : Nat) (b : Budget)
    (hstart : r ∈ startRows (mirrorKind r))
    (hchain : BucketChain r.beta rs)
    (hfresh : Fresh 0 0 (r :: rs))
    (hsupported : AllSupported (r :: rs))
    (hmatch : Matches b (r :: rs))
    (hlen : (r :: rs).length ≤ fuel + 1)
    (hcapacity : mirrorVisibleSum (r :: rs) ≤ 120) :
    fastSearch (fuel + 1) b = true := by
  by_cases hdone : b.done = true
  · simp [fastSearch, hdone]
  · have hdoneFalse : b.done = false := by
      cases h : b.done <;> simp_all
    have hrequired : b.requiredVisible ≤ 120 := by
      have hle := requiredVisible_le_of_matches hsupported hmatch
      omega
    rcases hfresh with ⟨_hblock, _hvisible, hfreshTail⟩
    have hrSupported : Supported (mirrorKind r) :=
      hsupported r (by simp)
    rcases consume_of_matches_cons hrSupported hmatch with
      ⟨b', hconsume, hmatchTail⟩
    have hcand : r ∈ startCandidateRows b :=
      mem_startCandidateRows_of_consume hstart hrSupported hconsume
    have hrec : fastSearchAux fuel r.beta b' (blockBit r) r.visible
        (kindVisible (mirrorKind r)) = true :=
      fastSearchAux_complete rs fuel r.beta b' (blockBit r) r.visible
        (kindVisible (mirrorKind r)) hchain (by simpa using hfreshTail)
        (fun s hs => hsupported s (by simp [hs])) hmatchTail (by
          simpa using hlen) (by simpa [mirrorVisibleSum] using hcapacity)
    simp only [fastSearch, hdoneFalse, Bool.false_eq_true, ↓reduceIte,
      hrequired, List.any_eq_true]
    exact ⟨r, hcand, by simp [hconsume, hrec]⟩

theorem normalized_fastSearch_complete
    (rows : List MarkedRow) (fuel : Nat) (b : Budget)
    (hadm : ∀ x ∈ rows, Admissible x)
    (hchain : rows.IsChain MarkedCompatible)
    (hpair : rows.Pairwise MarkedDisjoint)
    (hfirst : rows ≠ [] → rows.head!.row.start = 1)
    (hmatch : ModelMatches b rows)
    (hlen : rows.length ≤ fuel) :
    fastSearch fuel b = true := by
  cases rows with
  | nil =>
      have hm : Matches b [] :=
        (matches_map_encode b [] (by simp)).mpr hmatch
      have hd := matches_nil_done hm
      cases fuel <;> simp [fastSearch, hd]
  | cons x xs =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hx : Admissible x := hadm x (by simp)
          have hstart : encode x ∈ startRows (mirrorKind (encode x)) := by
            rw [mirrorKind_encode x hx]
            apply encode_mem_startRows x hx
            simpa using hfirst (by simp)
          have hchain' : BucketChain (encode x).beta (xs.map encode) :=
            bucketChain_map_encode x xs
              (fun y hy => hadm y (by simp [hy])) hchain
          have hpair' : (List.map encode (x :: xs)).Pairwise mirrorDisjoint := by
            apply List.pairwise_map.mpr
            exact hpair.imp (fun {a b} hab =>
              (mirrorDisjoint_encode_iff a b).mpr hab)
          have hfresh : Fresh 0 0 (encode x :: xs.map encode) := by
            apply fresh_zero_of_pairwise
            simpa using hpair'
          apply fastSearch_complete_mirror (encode x) (xs.map encode) fuel b
            hstart hchain' hfresh
          · simpa using supported_map_encode (x :: xs) hadm
          · exact (matches_map_encode b (x :: xs) hadm).mpr hmatch
          · simpa using hlen
          · calc
              mirrorVisibleSum (encode x :: xs.map encode) =
                  ((x :: xs).map fun y => y.visibleMask.card).sum := by
                    simpa using mirrorVisibleSum_map_encode (x :: xs) hadm
              _ ≤ 120 := visible_card_sum_le_120 (x :: xs) hpair

theorem no_trail_of_fast_mirror_empty
    (fuel : Nat) (b : Budget) (hempty : fastSearch fuel b = false)
    (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x)
    (hchain : rows.IsChain MarkedCompatible)
    (hpair : rows.Pairwise MarkedDisjoint)
    (hmatch : ModelMatches b rows)
    (hlen : rows.length ≤ fuel) : False := by
  cases rows with
  | nil =>
      have htrue := normalized_fastSearch_complete [] fuel b (by simp)
        (by simp) (by simp) (by simp) hmatch hlen
      rw [hempty] at htrue
      simp at htrue
  | cons x xs =>
      let normalized := (x :: xs).map (relabelMarkedRow x.row.start.symm)
      have hadm' : ∀ y ∈ normalized, Admissible y := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        exact (admissible_relabel_iff _ z).mpr (hadm z hz)
      have hchain' : normalized.IsChain MarkedCompatible :=
        (markedChain_map_relabel_iff _ _).mpr hchain
      have hpair' : normalized.Pairwise MarkedDisjoint :=
        (markedPairwise_map_relabel_iff _ _).mpr hpair
      have hfirst' : normalized ≠ [] →
          normalized.head!.row.start = 1 := by
        intro _
        change (relabelPerm x.row.start.symm x.row.start) = 1
        exact relabelPerm_self_symm x.row.start
      have hmatch' : ModelMatches b normalized :=
        (modelMatches_map_relabel_iff _ b _).mpr hmatch
      have hlen' : normalized.length ≤ fuel := by simpa [normalized] using hlen
      have htrue := normalized_fastSearch_complete normalized fuel b
        hadm' hchain' hpair' hfirst' hmatch' hlen'
      rw [hempty] at htrue
      simp at htrue

/-! ## P1/P2-aware reflected search

The capacity oracle also uses the two proved phase exclusions: five
consecutive full rows are impossible, and an ordinary reset cannot be
adjacent to four consecutive full rows.  `PhaseState` remembers only the
last four row kinds, which is exactly the context needed to apply those
rules.  The model proof below establishes that this additional pruning is
complete before it is used by the faster search.
-/

set_option maxHeartbeats 1000000

inductive PhaseTag where
  | full
  | reset
  | other
  deriving DecidableEq, Repr, Fintype

def phaseTag : Kind → PhaseTag
  | .full => .full
  | .reset _ => .reset
  | _ => .other

structure PhaseState where
  run : Nat := 0
  room : Nat := 4
  deriving DecidableEq, Repr

def PhaseState.empty : PhaseState := {}

def PhaseState.shiftTag (s : PhaseState) (k : PhaseTag) : PhaseState :=
  match k with
  | .full => ⟨s.run + 1, s.room - 1⟩
  | .reset => ⟨0, 3⟩
  | .other => ⟨0, 4⟩

def PhaseState.shift (s : PhaseState) (k : Kind) : PhaseState :=
  s.shiftTag (phaseTag k)

def phaseState4 (a b c d : Kind) : PhaseState :=
  (((PhaseState.empty.shift a).shift b).shift c).shift d

def phaseStateTags4 (a b c d : PhaseTag) : PhaseState :=
  (((PhaseState.empty.shiftTag a).shiftTag b).shiftTag c).shiftTag d

def IsFullKind : Kind → Prop
  | .full => True
  | _ => False

def IsResetKind : Kind → Prop
  | .reset _ => True
  | _ => False

@[simp] theorem phaseTag_eq_full_iff {k : Kind} :
    phaseTag k = .full ↔ IsFullKind k := by
  cases k <;> simp [phaseTag, IsFullKind]

@[simp] theorem phaseTag_eq_reset_iff {k : Kind} :
    phaseTag k = .reset ↔ IsResetKind k := by
  cases k <;> simp [phaseTag, IsResetKind]

instance (k : Kind) : Decidable (IsFullKind k) := by
  cases k <;> simp [IsFullKind] <;> infer_instance

instance (k : Kind) : Decidable (IsResetKind k) := by
  cases k <;> simp [IsResetKind] <;> infer_instance

def OptionHolds {α : Type*} (p : α → Prop) : Option α → Prop
  | none => False
  | some k => p k

instance {α : Type*} (p : α → Prop) [DecidablePred p] (o : Option α) :
    Decidable (OptionHolds p o) := by
  cases o <;> simp [OptionHolds] <;> infer_instance

theorem isFullKind_iff {k : Kind} : IsFullKind k ↔ k = .full := by
  cases k <;> simp [IsFullKind]

theorem isResetKind_iff {k : Kind} :
    IsResetKind k ↔ ∃ w, k = .reset w := by
  cases k <;> simp [IsResetKind]

def WindowTagForbidden (a b c d e : PhaseTag) : Prop :=
  (a = .full ∧ b = .full ∧ c = .full ∧ d = .full ∧ e = .full) ∨
    (a = .full ∧ b = .full ∧ c = .full ∧ d = .full ∧ e = .reset) ∨
    (a = .reset ∧ b = .full ∧ c = .full ∧ d = .full ∧ e = .full)

instance (a b c d e : PhaseTag) :
    Decidable (WindowTagForbidden a b c d e) := by
  unfold WindowTagForbidden
  infer_instance

def PhaseTagAllowed (s : PhaseState) (k : PhaseTag) : Prop :=
  match k with
  | .full => 0 < s.room
  | .reset => s.run < 4
  | .other => True

instance (s : PhaseState) (k : PhaseTag) :
    Decidable (PhaseTagAllowed s k) := by
  cases k <;> simp [PhaseTagAllowed] <;> infer_instance

def PhaseAllowed (s : PhaseState) (k : Kind) : Prop :=
  PhaseTagAllowed s (phaseTag k)

instance (s : PhaseState) (k : Kind) : Decidable (PhaseAllowed s k) := by
  unfold PhaseAllowed
  infer_instance

def NoBadFrom : PhaseState → List Kind → Prop
  | _, [] => True
  | s, k :: ks => PhaseAllowed s k ∧ NoBadFrom (s.shift k) ks

def windowAllowed : List MarkedRow → Prop
  | a :: b :: c :: d :: e :: _ =>
      PhaseAllowed (phaseState4 (modelKind a) (modelKind b)
        (modelKind c) (modelKind d)) (modelKind e)
  | _ => True

def GoodWindows : List MarkedRow → Prop
  | [] => True
  | x :: xs => windowAllowed (x :: xs) ∧ GoodWindows xs

theorem visibleMask_eq_classMask_of_omitted_empty (x : MarkedRow)
    (hx : x.omitted = ∅) :
    x.visibleMask = x.row.classMask := by
  have hrow : x = MarkedRow.ofRow x.row := by
    cases x
    simp_all [MarkedRow.ofRow]
  rw [hrow]
  exact MarkedRow.ofRow_visibleMask x.row

theorem compatibleTrail_rows_of_modelTrail (rows : List MarkedRow)
    (htrail : ModelTrail rows)
    (hempty : ∀ x ∈ rows, x.omitted = ∅) :
    CompatibleTrail (rows.map MarkedRow.row) := by
  constructor
  · apply (List.isChain_map MarkedRow.row).mpr
    exact htrail.2.1.imp (by
      intro x y hxy
      exact hxy)
  · apply List.pairwise_map.mpr
    exact htrail.2.2.imp_of_mem (by
      intro x y hx hy hxy
      rcases hxy with ⟨hblock, hvisible⟩
      refine ⟨hblock, ?_⟩
      rw [← visibleMask_eq_classMask_of_omitted_empty x
          (hempty x hx),
        ← visibleMask_eq_classMask_of_omitted_empty y
          (hempty y hy)]
      exact hvisible)

theorem modelKind_full_row {x : MarkedRow} (hx : modelKind x = .full) :
    x.omitted = ∅ ∧ x.row = fullRow x.row.start := by
  rcases x with ⟨⟨p, L⟩, s⟩
  simp only [modelKind] at hx
  split at hx
  next hs =>
    split at hx
    next hL =>
      constructor
      · exact hs
      · simp only [fullRow, rowOfLength]
        congr
        apply Fin.ext
        exact hL
    next => split at hx <;> simp_all
  next =>
    split at hx
    next => simp at hx
    next => split at hx <;> simp_all

theorem modelKind_reset_row {x : MarkedRow} {w : Nat}
    (hx : modelKind x = .reset w) :
    x.omitted = ∅ ∧ ∃ l : Fin 3, x.row = resetRow x.row.start l := by
  rcases x with ⟨⟨p, L⟩, s⟩
  simp only [modelKind] at hx
  split at hx
  next hs =>
    split at hx
    next => simp at hx
    next hnotFull =>
      split at hx
      next => simp at hx
      next hnotLoop =>
        refine ⟨hs, ⟨L.val, ?_⟩, ?_⟩
        · have hle := L.isLt
          omega
        · simp only [resetRow, rowOfLength]
  next =>
    split at hx
    next => simp at hx
    next => split at hx <;> simp_all

theorem phaseTag_not_allowed_forbidden (a b c d e : PhaseTag)
    (hnot : ¬ PhaseTagAllowed (phaseStateTags4 a b c d) e) :
    WindowTagForbidden a b c d e := by
  native_decide +revert

theorem phaseTag_shift_window (a b c d e : PhaseTag)
    (hallowed : PhaseTagAllowed (phaseStateTags4 a b c d) e) :
    (phaseStateTags4 a b c d).shiftTag e =
      phaseStateTags4 b c d e := by
  native_decide +revert

theorem phaseTag_first_four_allowed (a b c d : PhaseTag) :
    PhaseTagAllowed PhaseState.empty a ∧
      PhaseTagAllowed (PhaseState.empty.shiftTag a) b ∧
      PhaseTagAllowed ((PhaseState.empty.shiftTag a).shiftTag b) c ∧
      PhaseTagAllowed
        (((PhaseState.empty.shiftTag a).shiftTag b).shiftTag c) d := by
  native_decide +revert

theorem phase_window_not_forbidden (a b c d e : MarkedRow)
    (htrail : ModelTrail [a, b, c, d, e]) :
    ¬ WindowTagForbidden (phaseTag (modelKind a)) (phaseTag (modelKind b))
      (phaseTag (modelKind c)) (phaseTag (modelKind d))
      (phaseTag (modelKind e)) := by
  intro hbad
  simp only [WindowTagForbidden, phaseTag_eq_full_iff,
    phaseTag_eq_reset_iff] at hbad
  rcases hbad with hfive | hleft | hright
  · rcases hfive with ⟨ha, hb, hc, hd, he⟩
    have ea := modelKind_full_row (isFullKind_iff.mp ha)
    have eb := modelKind_full_row (isFullKind_iff.mp hb)
    have ec := modelKind_full_row (isFullKind_iff.mp hc)
    have ed := modelKind_full_row (isFullKind_iff.mp hd)
    have ee := modelKind_full_row (isFullKind_iff.mp he)
    have htRows := compatibleTrail_rows_of_modelTrail [a, b, c, d, e] htrail
      (by simp [ea.1, eb.1, ec.1, ed.1, ee.1])
    change CompatibleTrail [a.row, b.row, c.row, d.row, e.row] at htRows
    have hrows :
        [a.row, b.row, c.row, d.row, e.row] =
          [fullRow a.row.start, fullRow b.row.start, fullRow c.row.start,
            fullRow d.row.start, fullRow e.row.start] := by
      exact congrArg₂ (fun x xs => x :: xs) ea.2
        (congrArg₂ (fun x xs => x :: xs) eb.2
          (congrArg₂ (fun x xs => x :: xs) ec.2
            (congrArg₂ (fun x xs => x :: xs) ed.2
              (congrArg₂ (fun x xs => x :: xs) ee.2 rfl))))
    have ht : CompatibleTrail
        [fullRow a.row.start, fullRow b.row.start, fullRow c.row.start,
          fullRow d.row.start, fullRow e.row.start] :=
      hrows ▸ htRows
    have h01 := full_pair_of_compatibleTrail_cons
      a.row.start b.row.start _ ht
    have ht1 : CompatibleTrail
        [fullRow b.row.start, fullRow c.row.start, fullRow d.row.start,
          fullRow e.row.start] :=
      ⟨ht.1.tail, ht.2.tail⟩
    have h12 := full_pair_of_compatibleTrail_cons
      b.row.start c.row.start _ ht1
    have ht2 : CompatibleTrail
        [fullRow c.row.start, fullRow d.row.start, fullRow e.row.start] :=
      ⟨ht1.1.tail, ht1.2.tail⟩
    have h23 := full_pair_of_compatibleTrail_cons
      c.row.start d.row.start _ ht2
    have ht3 : CompatibleTrail
        [fullRow d.row.start, fullRow e.row.start] :=
      ⟨ht2.1.tail, ht2.2.tail⟩
    have h34 := full_pair_of_compatibleTrail_cons
      d.row.start e.row.start _ ht3
    have h04 : Disjoint (fullClassMask a.row.start)
        (fullClassMask e.row.start) := by
      have hp : RowDisjoint (fullRow a.row.start) (fullRow e.row.start) :=
        (List.pairwise_cons.mp ht.2).1
        (fullRow e.row.start) (by simp)
      have hc : Disjoint (fullRow a.row.start).classMask
          (fullRow e.row.start).classMask := hp.2
      simpa only [fullRow_classMask_eq_fullClassMask] using hc
    exact no_five_pairwise_disjoint_full_rows _ _ _ _ _
      h01 h12 h23 h34 h04
  · rcases hleft with ⟨ha, hb, hc, hd, he⟩
    have ea := modelKind_full_row (isFullKind_iff.mp ha)
    have eb := modelKind_full_row (isFullKind_iff.mp hb)
    have ec := modelKind_full_row (isFullKind_iff.mp hc)
    have ed := modelKind_full_row (isFullKind_iff.mp hd)
    rcases isResetKind_iff.mp he with ⟨w, he⟩
    rcases modelKind_reset_row (x := e) he with ⟨ee, l, el⟩
    have htRows := compatibleTrail_rows_of_modelTrail [a, b, c, d, e] htrail
      (by simp [ea.1, eb.1, ec.1, ed.1, ee])
    change CompatibleTrail [a.row, b.row, c.row, d.row, e.row] at htRows
    have hrows :
        [a.row, b.row, c.row, d.row, e.row] =
          [fullRow a.row.start, fullRow b.row.start, fullRow c.row.start,
            fullRow d.row.start, resetRow e.row.start l] := by
      exact congrArg₂ (fun x xs => x :: xs) ea.2
        (congrArg₂ (fun x xs => x :: xs) eb.2
          (congrArg₂ (fun x xs => x :: xs) ec.2
            (congrArg₂ (fun x xs => x :: xs) ed.2
              (congrArg₂ (fun x xs => x :: xs) el rfl))))
    have ht : CompatibleTrail
        [fullRow a.row.start, fullRow b.row.start, fullRow c.row.start,
          fullRow d.row.start, resetRow e.row.start l] :=
      hrows ▸ htRows
    exact no_four_fulls_then_reset _ _ _ _ _ l ht
  · rcases hright with ⟨ha, hb, hc, hd, he⟩
    rcases isResetKind_iff.mp ha with ⟨w, ha⟩
    rcases modelKind_reset_row (x := a) ha with ⟨ea, l, al⟩
    have eb := modelKind_full_row (isFullKind_iff.mp hb)
    have ec := modelKind_full_row (isFullKind_iff.mp hc)
    have ed := modelKind_full_row (isFullKind_iff.mp hd)
    have ee := modelKind_full_row (isFullKind_iff.mp he)
    have htRows := compatibleTrail_rows_of_modelTrail [a, b, c, d, e] htrail
      (by simp [ea, eb.1, ec.1, ed.1, ee.1])
    change CompatibleTrail [a.row, b.row, c.row, d.row, e.row] at htRows
    have hrows :
        [a.row, b.row, c.row, d.row, e.row] =
          [resetRow a.row.start l, fullRow b.row.start, fullRow c.row.start,
            fullRow d.row.start, fullRow e.row.start] := by
      exact congrArg₂ (fun x xs => x :: xs) al
        (congrArg₂ (fun x xs => x :: xs) eb.2
          (congrArg₂ (fun x xs => x :: xs) ec.2
            (congrArg₂ (fun x xs => x :: xs) ed.2
              (congrArg₂ (fun x xs => x :: xs) ee.2 rfl))))
    have ht : CompatibleTrail
        [resetRow a.row.start l, fullRow b.row.start, fullRow c.row.start,
          fullRow d.row.start, fullRow e.row.start] :=
      hrows ▸ htRows
    exact no_reset_then_four_fulls _ _ _ _ _ l ht

theorem phase_window_allowed (a b c d e : MarkedRow)
    (htrail : ModelTrail [a, b, c, d, e]) :
    PhaseAllowed (phaseState4 (modelKind a) (modelKind b)
      (modelKind c) (modelKind d)) (modelKind e) := by
  have hnot := phase_window_not_forbidden a b c d e htrail
  by_contra hallowed
  apply hnot
  exact phaseTag_not_allowed_forbidden
    (phaseTag (modelKind a)) (phaseTag (modelKind b))
    (phaseTag (modelKind c)) (phaseTag (modelKind d))
    (phaseTag (modelKind e)) (by
      simpa [PhaseAllowed, phaseState4, phaseStateTags4,
        PhaseState.shift] using hallowed)

theorem goodWindows_of_modelTrail :
    ∀ rows : List MarkedRow, ModelTrail rows → GoodWindows rows
  | [], _ => by simp [GoodWindows]
  | x :: xs, htrail => by
      constructor
      · cases xs with
        | nil => trivial
        | cons b xs =>
          cases xs with
          | nil => trivial
          | cons c xs =>
            cases xs with
            | nil => trivial
            | cons d xs =>
              cases xs with
              | nil => trivial
              | cons e rest =>
                simp only [windowAllowed]
                apply phase_window_allowed x b c d e
                have hchain := htrail.2.1.take 5
                have hpair := htrail.2.2.take (i := 5)
                refine ⟨?_, ?_, ?_⟩
                · intro y hy
                  apply htrail.1 y
                  simp only [List.mem_cons, List.mem_singleton] at hy ⊢
                  tauto
                · simpa using hchain
                · simpa using hpair
      · apply goodWindows_of_modelTrail xs
        exact ⟨(fun y hy => htrail.1 y (by simp [hy])),
          htrail.2.1.tail, htrail.2.2.tail⟩

theorem noBadFrom_state4_of_good :
    ∀ (a b c d : MarkedRow) (rest : List MarkedRow),
      GoodWindows (a :: b :: c :: d :: rest) →
      NoBadFrom (phaseState4 (modelKind a) (modelKind b)
        (modelKind c) (modelKind d)) (rest.map modelKind)
  | _, _, _, _, [], _ => by simp [NoBadFrom]
  | a, b, c, d, e :: rest, hgood => by
      constructor
      · exact hgood.1
      · have hshift := phaseTag_shift_window
          (phaseTag (modelKind a)) (phaseTag (modelKind b))
          (phaseTag (modelKind c)) (phaseTag (modelKind d))
          (phaseTag (modelKind e)) (by
            simpa [PhaseAllowed, phaseState4, phaseStateTags4,
              PhaseState.shift] using hgood.1)
        rw [show (phaseState4 (modelKind a) (modelKind b)
              (modelKind c) (modelKind d)).shift (modelKind e) =
            phaseState4 (modelKind b) (modelKind c)
              (modelKind d) (modelKind e) by
          simpa [phaseState4, phaseStateTags4, PhaseState.shift] using hshift]
        exact noBadFrom_state4_of_good b c d e rest hgood.2

theorem noBadFrom_empty_of_good (rows : List MarkedRow)
    (hgood : GoodWindows rows) :
    NoBadFrom PhaseState.empty (rows.map modelKind) := by
  cases rows with
  | nil => simp [NoBadFrom]
  | cons a rows =>
    cases rows with
    | nil =>
      have hall := phaseTag_first_four_allowed
        (phaseTag (modelKind a)) .other .other .other
      simp only [List.map_cons, List.map_nil, NoBadFrom]
      exact ⟨by simpa [PhaseAllowed] using hall.1, trivial⟩
    | cons b rows =>
      cases rows with
      | nil =>
        have hall := phaseTag_first_four_allowed
          (phaseTag (modelKind a)) (phaseTag (modelKind b)) .other .other
        simp only [List.map_cons, List.map_nil, NoBadFrom]
        exact ⟨by simpa [PhaseAllowed] using hall.1,
          by simpa [PhaseAllowed, PhaseState.shift] using hall.2.1⟩
      | cons c rows =>
        cases rows with
        | nil =>
          have hall := phaseTag_first_four_allowed
            (phaseTag (modelKind a)) (phaseTag (modelKind b))
            (phaseTag (modelKind c)) .other
          simp only [List.map_cons, List.map_nil, NoBadFrom]
          exact ⟨by simpa [PhaseAllowed] using hall.1,
            by simpa [PhaseAllowed, PhaseState.shift] using hall.2.1,
            by simpa [PhaseAllowed, PhaseState.shift] using hall.2.2.1⟩
        | cons d rest =>
          have hall := phaseTag_first_four_allowed
            (phaseTag (modelKind a)) (phaseTag (modelKind b))
            (phaseTag (modelKind c)) (phaseTag (modelKind d))
          simp only [List.map_cons, NoBadFrom]
          refine ⟨by simpa [PhaseAllowed] using hall.1, ?_⟩
          refine ⟨by
            simpa [PhaseAllowed, PhaseState.shift] using hall.2.1, ?_⟩
          refine ⟨by
            simpa [PhaseAllowed, PhaseState.shift] using hall.2.2.1, ?_⟩
          refine ⟨by
            simpa [PhaseAllowed, PhaseState.shift] using hall.2.2.2, ?_⟩
          simpa [PhaseState.shift, phaseState4] using
            noBadFrom_state4_of_good a b c d rest hgood

theorem modelTrail_noBadFrom (rows : List MarkedRow)
    (htrail : ModelTrail rows) :
    NoBadFrom PhaseState.empty (rows.map modelKind) :=
  noBadFrom_empty_of_good rows (goodWindows_of_modelTrail rows htrail)

theorem noBadFrom_map_encode (s : PhaseState) (rows : List MarkedRow)
    (hadm : ∀ x ∈ rows, Admissible x)
    (hbad : NoBadFrom s (rows.map modelKind)) :
    NoBadFrom s ((rows.map encode).map mirrorKind) := by
  induction rows generalizing s with
  | nil => trivial
  | cons x xs ih =>
      simp only [List.map_cons, NoBadFrom] at hbad ⊢
      rw [mirrorKind_encode x (hadm x (by simp))]
      exact ⟨hbad.1,
        ih _ (fun y hy => hadm y (by simp [hy])) hbad.2⟩

def Tally.phaseOther (t : Tally) : Nat :=
  t.loops + t.single1 + t.single2 + t.single3 + t.double

def Tally.phaseFullCapacity (t : Tally) (s : PhaseState) : Nat :=
  s.room + 3 * t.resets + 4 * t.phaseOther

def Budget.phaseOther (b : Budget) : Nat :=
  b.loops + b.single1 + b.single2 + b.single3 + b.double

def Budget.phaseFullCapacity (b : Budget) (s : PhaseState) : Nat :=
  s.room + 3 * b.resets + 4 * b.phaseOther

theorem mirrorTally_fulls_le_phase (xs : List MirrorMarkedRow)
    (s : PhaseState)
    (hsupported : AllSupported xs)
    (hphase : NoBadFrom s (xs.map mirrorKind)) :
    (mirrorTally xs).fulls ≤ (mirrorTally xs).phaseFullCapacity s := by
  induction xs generalizing s with
  | nil => simp [mirrorTally, Tally.phaseFullCapacity]
  | cons r rs ih =>
      have hr := hsupported r (by simp)
      have hrs : AllSupported rs := fun y hy => hsupported y (by simp [hy])
      simp only [List.map_cons, NoBadFrom] at hphase
      have hi := ih (s.shift (mirrorKind r)) hrs hphase.2
      simp only [mirrorTally]
      rcases hr with h | h | h | h | h | h | h | h | h <;>
        rw [h] at hi hphase ⊢ <;>
        simp [mirrorTally, Tally.addKind, Tally.phaseFullCapacity,
          Tally.phaseOther, PhaseState.shift, PhaseState.shiftTag, phaseTag,
          PhaseAllowed, PhaseTagAllowed] at hi hphase ⊢ <;>
        omega

theorem requiredFull_le_phase {b : Budget} {xs : List MirrorMarkedRow}
    {s : PhaseState}
    (hsupported : AllSupported xs)
    (hmatch : Matches b xs)
    (hphase : NoBadFrom s (xs.map mirrorKind)) :
    b.fullNeed ≤ b.phaseFullCapacity s := by
  have hfull := mirrorTally_fulls_le_phase xs s hsupported hphase
  rcases hmatch with ⟨hf, hr, _hw, hl, hs1, hs2, hs3, hd⟩
  simp [Budget.phaseFullCapacity, Budget.phaseOther,
    Tally.phaseFullCapacity, Tally.phaseOther, hr, hl, hs1, hs2, hs3, hd] at hfull ⊢
  omega

theorem mirrorTally_reset_weight_bounds (xs : List MirrorMarkedRow)
    (hsupported : AllSupported xs) :
    2 * (mirrorTally xs).resets ≤ (mirrorTally xs).weight ∧
      (mirrorTally xs).weight ≤ 4 * (mirrorTally xs).resets := by
  induction xs with
  | nil => simp [mirrorTally]
  | cons r rs ih =>
      have hr := hsupported r (by simp)
      have hrs : AllSupported rs := fun y hy => hsupported y (by simp [hy])
      have hi := ih hrs
      simp only [mirrorTally]
      rcases hr with h | h | h | h | h | h | h | h | h <;>
        rw [h] <;> simp [Tally.addKind] at hi ⊢ <;> omega

theorem reset_weight_feasible_of_matches {b : Budget}
    {xs : List MirrorMarkedRow}
    (hsupported : AllSupported xs) (hmatch : Matches b xs) :
    2 * b.resets ≤ b.weight ∧ b.weight ≤ 4 * b.resets := by
  have hbounds := mirrorTally_reset_weight_bounds xs hsupported
  rcases hmatch with ⟨_hf, hr, hw, _⟩
  omega

def phaseSearchAux :
    Buckets → Nat → Nat → Budget → Nat → Nat → Nat → PhaseState → Bool
  | _, 0, _, b, _, _, _, _ => b.done
  | bs, fuel + 1, curBeta, b, usedBlocks, usedClasses, usedVisible, phase =>
      if b.done then true
      else if usedVisible + b.requiredVisible ≤ 120 then
        if 2 * b.resets ≤ b.weight ∧ b.weight ≤ 4 * b.resets then
          if b.fullNeed ≤ b.phaseFullCapacity phase then
            (candidateRowsWith bs b curBeta).any fun r =>
              if decide (PhaseAllowed phase (mirrorKind r)) &&
                  (usedBlocks &&& blockBit r) == 0 &&
                  (usedClasses &&& r.visible) == 0 then
                match b.consume (mirrorKind r) with
                | some b' =>
                    phaseSearchAux bs fuel r.beta b'
                      (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
                      (usedVisible + kindVisible (mirrorKind r))
                      (phase.shift (mirrorKind r))
                | none => false
              else false
          else false
        else false
      else false

def phaseSearch : Nat → Budget → Bool
  | 0, b => b.done
  | fuel + 1, b =>
      let bs := buckets
      if b.done then true
      else if b.requiredVisible ≤ 120 then
        if 2 * b.resets ≤ b.weight ∧ b.weight ≤ 4 * b.resets then
          if b.fullNeed ≤ b.phaseFullCapacity PhaseState.empty then
            (startCandidateRows b).any fun r =>
              if decide (PhaseAllowed PhaseState.empty (mirrorKind r)) then
                match b.consume (mirrorKind r) with
                | some b' =>
                    phaseSearchAux bs fuel r.beta b' (blockBit r) r.visible
                      (kindVisible (mirrorKind r))
                      (PhaseState.empty.shift (mirrorKind r))
                | none => false
              else false
          else false
        else false
      else false

theorem phaseSearchAux_complete
    (xs : List MirrorMarkedRow) (fuel curBeta : Nat) (b : Budget)
    (usedBlocks usedClasses usedVisible : Nat) (phase : PhaseState)
    (hchain : BucketChain curBeta xs)
    (hfresh : Fresh usedBlocks usedClasses xs)
    (hsupported : AllSupported xs)
    (hmatch : Matches b xs)
    (hphase : NoBadFrom phase (xs.map mirrorKind))
    (hlen : xs.length ≤ fuel)
    (hcapacity : usedVisible + mirrorVisibleSum xs ≤ 120) :
    phaseSearchAux buckets fuel curBeta b usedBlocks usedClasses
      usedVisible phase = true := by
  induction xs generalizing fuel curBeta b usedBlocks usedClasses usedVisible phase with
  | nil =>
      have hdone := matches_nil_done hmatch
      cases fuel <;> simp [phaseSearchAux, hdone]
  | cons r rs ih =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          by_cases hdone : b.done = true
          · simp [phaseSearchAux, hdone]
          · have hdoneFalse : b.done = false := by
              cases h : b.done <;> simp_all
            have hrequired :
                usedVisible + b.requiredVisible ≤ 120 := by
              have hle := requiredVisible_le_of_matches hsupported hmatch
              omega
            rcases hchain with ⟨hbucket, hchainTail⟩
            rcases hfresh with ⟨hblock, hvisible, hfreshTail⟩
            have hrSupported : Supported (mirrorKind r) :=
              hsupported r (by simp)
            rcases consume_of_matches_cons hrSupported hmatch with
              ⟨b', hconsume, hmatchTail⟩
            have hcand : r ∈ candidateRows b curBeta :=
              mem_candidateRows_of_consume hbucket hrSupported hconsume
            have hcapacityTail :
                usedVisible + kindVisible (mirrorKind r) +
                    mirrorVisibleSum rs ≤ 120 := by
              simpa [mirrorVisibleSum, Nat.add_assoc] using hcapacity
            have hcandWith : r ∈ candidateRowsWith buckets b curBeta := by
              simpa [candidateRows, candidateRowsWith, kindBucket] using hcand
            have hphaseHead : PhaseAllowed phase (mirrorKind r) :=
              hphase.1
            have hphaseRequired :
                b.fullNeed ≤ b.phaseFullCapacity phase :=
              requiredFull_le_phase hsupported hmatch hphase
            have hreset :
                2 * b.resets ≤ b.weight ∧ b.weight ≤ 4 * b.resets :=
              reset_weight_feasible_of_matches hsupported hmatch
            have hrec : phaseSearchAux buckets fuel r.beta b'
                (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
                (usedVisible + kindVisible (mirrorKind r))
                (phase.shift (mirrorKind r)) = true :=
              ih fuel r.beta b' (usedBlocks ||| blockBit r)
                (usedClasses ||| r.visible)
                (usedVisible + kindVisible (mirrorKind r))
                (phase.shift (mirrorKind r))
                hchainTail hfreshTail
                (fun s hs => hsupported s (by simp [hs])) hmatchTail
                hphase.2 (by simpa using hlen) hcapacityTail
            simp only [phaseSearchAux, hdoneFalse, Bool.false_eq_true,
              ↓reduceIte, hrequired, hreset, hphaseRequired]
            apply List.any_eq_true.mpr
            exact ⟨r, hcandWith, by
              simp [hphaseHead, hblock, hvisible, hconsume, hrec]⟩

theorem normalized_phaseSearch_complete
    (rows : List MarkedRow) (fuel : Nat) (b : Budget)
    (htrail : ModelTrail rows)
    (hfirst : rows ≠ [] → rows.head!.row.start = 1)
    (hmatch : ModelMatches b rows)
    (hlen : rows.length ≤ fuel) :
    phaseSearch fuel b = true := by
  cases rows with
  | nil =>
      have hm : Matches b [] :=
        (matches_map_encode b [] (by simp)).mpr hmatch
      have hd := matches_nil_done hm
      cases fuel <;> simp [phaseSearch, hd]
  | cons x xs =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          have hx : Admissible x := htrail.1 x (by simp)
          have hstart : encode x ∈ startRows (mirrorKind (encode x)) := by
            rw [mirrorKind_encode x hx]
            apply encode_mem_startRows x hx
            simpa using hfirst (by simp)
          have hchain' : BucketChain (encode x).beta (xs.map encode) :=
            bucketChain_map_encode x xs
              (fun y hy => htrail.1 y (by simp [hy])) htrail.2.1
          have hpair' : (List.map encode (x :: xs)).Pairwise mirrorDisjoint := by
            apply List.pairwise_map.mpr
            exact htrail.2.2.imp (fun {a b} hab =>
              (mirrorDisjoint_encode_iff a b).mpr hab)
          have hfresh : Fresh 0 0 (encode x :: xs.map encode) := by
            apply fresh_zero_of_pairwise
            simpa using hpair'
          have hphaseModel := modelTrail_noBadFrom (x :: xs) htrail
          have hphase := noBadFrom_map_encode PhaseState.empty (x :: xs)
            htrail.1 hphaseModel
          have hphaseHead :
              PhaseAllowed PhaseState.empty (mirrorKind (encode x)) := hphase.1
          have hrSupported : Supported (mirrorKind (encode x)) := by
            rw [mirrorKind_encode x hx]
            exact admissible_kind_supported x hx
          have hm : Matches b ((x :: xs).map encode) :=
            (matches_map_encode b (x :: xs) htrail.1).mpr hmatch
          have hphaseRequired :
              b.fullNeed ≤ b.phaseFullCapacity PhaseState.empty :=
            requiredFull_le_phase
              (supported_map_encode (x :: xs) htrail.1) hm hphase
          have hreset :
              2 * b.resets ≤ b.weight ∧ b.weight ≤ 4 * b.resets :=
            reset_weight_feasible_of_matches
              (supported_map_encode (x :: xs) htrail.1) hm
          rcases consume_of_matches_cons hrSupported hm with
            ⟨b', hconsume, hmatchTail⟩
          have hcand : encode x ∈ startCandidateRows b :=
            mem_startCandidateRows_of_consume hstart hrSupported hconsume
          have hcapacity :
              mirrorVisibleSum ((x :: xs).map encode) ≤ 120 := by
            calc
              mirrorVisibleSum ((x :: xs).map encode) =
                  ((x :: xs).map fun y => y.visibleMask.card).sum :=
                mirrorVisibleSum_map_encode (x :: xs) htrail.1
              _ ≤ 120 := visible_card_sum_le_120 (x :: xs) htrail.2.2
          have hrec : phaseSearchAux buckets fuel (encode x).beta b'
              (blockBit (encode x)) (encode x).visible
              (kindVisible (mirrorKind (encode x)))
              (PhaseState.empty.shift (mirrorKind (encode x))) = true :=
            phaseSearchAux_complete (xs.map encode) fuel (encode x).beta b'
              (blockBit (encode x)) (encode x).visible
              (kindVisible (mirrorKind (encode x)))
              (PhaseState.empty.shift (mirrorKind (encode x)))
              hchain' (by simpa using hfresh.2.2)
              (fun r hr => supported_map_encode (x :: xs) htrail.1 r
                (by simp [hr]))
              hmatchTail hphase.2 (by simpa using hlen)
              (by simpa [mirrorVisibleSum] using hcapacity)
          by_cases hdone : b.done = true
          · simp [phaseSearch, hdone]
          · have hdoneFalse : b.done = false := by
              cases h : b.done <;> simp_all
            have hrequired : b.requiredVisible ≤ 120 := by
              have hle := requiredVisible_le_of_matches
                (supported_map_encode (x :: xs) htrail.1) hm
              omega
            simp only [phaseSearch, hdoneFalse, Bool.false_eq_true,
              ↓reduceIte, hrequired, hreset, hphaseRequired]
            apply List.any_eq_true.mpr
            exact ⟨encode x, hcand, by
              simp [hphaseHead, hconsume, hrec]⟩

theorem no_trail_of_phase_mirror_empty
    (fuel : Nat) (b : Budget) (hempty : phaseSearch fuel b = false)
    (rows : List MarkedRow)
    (htrail : ModelTrail rows)
    (hmatch : ModelMatches b rows)
    (hlen : rows.length ≤ fuel) : False := by
  cases rows with
  | nil =>
      have htrue := normalized_phaseSearch_complete [] fuel b htrail
        (by simp) hmatch hlen
      rw [hempty] at htrue
      simp at htrue
  | cons x xs =>
      let normalized := (x :: xs).map (relabelMarkedRow x.row.start.symm)
      have htrail' : ModelTrail normalized := by
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          exact (admissible_relabel_iff _ z).mpr (htrail.1 z hz)
        · exact (markedChain_map_relabel_iff _ _).mpr htrail.2.1
        · exact (markedPairwise_map_relabel_iff _ _).mpr htrail.2.2
      have hfirst' : normalized ≠ [] →
          normalized.head!.row.start = 1 := by
        intro _
        change (relabelPerm x.row.start.symm x.row.start) = 1
        exact relabelPerm_self_symm x.row.start
      have hmatch' : ModelMatches b normalized :=
        (modelMatches_map_relabel_iff _ b _).mpr hmatch
      have hlen' : normalized.length ≤ fuel := by simpa [normalized] using hlen
      have htrue := normalized_phaseSearch_complete normalized fuel b
        htrail' hfirst' hmatch' hlen'
      rw [hempty] at htrue
      simp at htrue

/-! Exact witnesses use the same inexpensive pruning, but need no
completeness theorem: every returned decoded witness is checked directly
against `ModelTrail` and its requested profile by the capacity tables. -/

def exactCandidateRowsWith (bs : Buckets) (b : Budget) (code : Nat) :
    List MirrorMarkedRow :=
  availableKinds.flatMap fun k =>
    if (b.consumeExact k).isSome then kindBucketWith bs k code else []

def phaseFindExactAux :
    Buckets → Nat → Nat → Budget → Nat → Nat → Nat → PhaseState →
      Option (List MirrorMarkedRow)
  | _, 0, _, b, _, _, _, _ => if b.done then some [] else none
  | bs, fuel + 1, curBeta, b, usedBlocks, usedClasses, usedVisible, phase =>
      if b.done then some []
      else if decide (usedVisible + b.requiredVisible ≤ 120) &&
          decide (2 * b.resets ≤ b.weight ∧ b.weight ≤ 4 * b.resets) &&
          decide (b.fullNeed ≤ b.phaseFullCapacity phase) then
        firstSome (exactCandidateRowsWith bs b curBeta) fun r =>
          if decide (PhaseAllowed phase (mirrorKind r)) &&
              (usedBlocks &&& blockBit r) == 0 &&
              (usedClasses &&& r.visible) == 0 then
            match b.consumeExact (mirrorKind r) with
            | some b' =>
                match phaseFindExactAux bs fuel r.beta b'
                    (usedBlocks ||| blockBit r) (usedClasses ||| r.visible)
                    (usedVisible + kindVisible (mirrorKind r))
                    (phase.shift (mirrorKind r)) with
                | some rs => some (r :: rs)
                | none => none
            | none => none
          else none
      else none

def phaseFindExact : Nat → Budget → Option (List MirrorMarkedRow)
  | 0, b => if b.done then some [] else none
  | fuel + 1, b =>
      let bs := buckets
      if b.done then some []
      else if decide (b.requiredVisible ≤ 120) &&
          decide (2 * b.resets ≤ b.weight ∧ b.weight ≤ 4 * b.resets) &&
          decide (b.fullNeed ≤ b.phaseFullCapacity PhaseState.empty) then
        firstSome (exactStartCandidateRows b) fun r =>
          if decide (PhaseAllowed PhaseState.empty (mirrorKind r)) then
            match b.consumeExact (mirrorKind r) with
            | some b' =>
                match phaseFindExactAux bs fuel r.beta b'
                    (blockBit r) r.visible (kindVisible (mirrorKind r))
                    (PhaseState.empty.shift (mirrorKind r)) with
                | some rs => some (r :: rs)
                | none => none
            | none => none
          else none
      else none

def decodedPhaseWitness (fuel : Nat) (b : Budget) : List MarkedRow :=
  ((phaseFindExact fuel b).getD []).map decode

end Superperm6.Section57Closure.SearchCore
