import Superperm6.Rows

/-!
# Verified reset/full phase exclusions

This file begins a new, isolated verification layer for Sections 5--7.  It
formalizes the second pruning rule used by the finite row searches: a segment
of four full rows cannot be immediately adjacent to an ordinary reset row.

The proof does not trust a search transcript.  The already verified unique
full-row successor reduces four compatible full rows to the explicit
`p, G p, G² p, G³ p` sequence.  Lean then checks the remaining finite claim
for all 720 choices of `p`, all 720 reset starts, and all three reset lengths.
-/

namespace Superperm6.Section57Closure

open Superperm6

set_option maxHeartbeats 1000000

/-- Exact endpoint compatibility for two directed rows. -/
def RowCompatible (x y : Row) : Prop := x.beta = alpha y.start

instance (x y : Row) : Decidable (RowCompatible x y) := by
  unfold RowCompatible
  infer_instance

/-- The constraints shared by distinct component rows in one finite trail. -/
def RowDisjoint (x y : Row) : Prop :=
  x.block ≠ y.block ∧ Disjoint x.classMask y.classMask

instance (x y : Row) : Decidable (RowDisjoint x y) := by
  unfold RowDisjoint
  infer_instance

/-- A finite row trail has matching outer triples and globally distinct
distinguished blocks and visible rotation classes. -/
def CompatibleTrail (rows : List Row) : Prop :=
  rows.IsChain RowCompatible ∧ rows.Pairwise RowDisjoint

instance (rows : List Row) : Decidable (CompatibleTrail rows) := by
  unfold CompatibleTrail
  infer_instance

/-- Codes `0,1,2` are precisely the ordinary reset lengths `1,2,3`. -/
def resetRow (p : Perm6) (lengthCode : Fin 3) : Row :=
  rowOfLength p ⟨lengthCode.val, by omega⟩

/-! ## Simultaneous symbol relabeling -/

/-- Relabel permutation values by `σ`.  Position operations such as `F`, `R`,
and `G` commute with this action. -/
def relabelPerm (σ : Perm6) : Perm6 ≃ Perm6 where
  toFun p := p.trans σ
  invFun p := p.trans σ.symm
  left_inv p := by
    apply Equiv.ext
    intro i
    simp
  right_inv p := by
    apply Equiv.ext
    intro i
    simp

def relabelRow (σ : Perm6) (row : Row) : Row where
  start := relabelPerm σ row.start
  lengthCode := row.lengthCode

@[simp] theorem relabelPerm_apply (σ p : Perm6) (i : Symbol6) :
    relabelPerm σ p i = σ (p i) := rfl

@[simp] theorem relabelPerm_F (σ p : Perm6) :
    relabelPerm σ (F p) = F (relabelPerm σ p) := by
  apply Equiv.ext
  intro i
  rfl

@[simp] theorem relabelPerm_R (σ p : Perm6) :
    relabelPerm σ (R p) = R (relabelPerm σ p) := by
  apply Equiv.ext
  intro i
  rfl

@[simp] theorem relabelPerm_G (σ p : Perm6) :
    relabelPerm σ (G p) = G (relabelPerm σ p) := by
  apply Equiv.ext
  intro i
  rfl

theorem relabelPerm_F_iterate (σ p : Perm6) : ∀ n : ℕ,
    relabelPerm σ ((F^[n]) p) = (F^[n]) (relabelPerm σ p) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        relabelPerm_F, ih]

theorem relabelPerm_R_iterate (σ p : Perm6) : ∀ n : ℕ,
    relabelPerm σ ((R^[n]) p) = (R^[n]) (relabelPerm σ p) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        relabelPerm_R, ih]

@[simp] theorem relabelPerm_self_symm (p : Perm6) :
    relabelPerm p.symm p = 1 := by
  apply Equiv.ext
  intro i
  simp

theorem permWord_relabel (σ p : Perm6) :
    permWord (relabelPerm σ p) = (permWord p).map σ := by
  apply List.ext_get
  · simp
  · intro n hn hn'
    simp [permWord]

theorem relabelPerm_Rinv (σ p : Perm6) :
    relabelPerm σ (Rinv p) = Rinv (relabelPerm σ p) := by
  exact relabelPerm_R_iterate σ p 5

@[simp] theorem relabelRow_length (σ : Perm6) (row : Row) :
    (relabelRow σ row).length = row.length := rfl

theorem relabelRow_lastState (σ : Perm6) (row : Row) :
    (relabelRow σ row).lastState = relabelPerm σ row.lastState := by
  symm
  exact relabelPerm_F_iterate σ row.start row.lengthCode.val

theorem alpha_relabel (σ p : Perm6) :
    alpha (relabelPerm σ p) = (alpha p).map σ := by
  simp [alpha, permWord_relabel]

theorem beta_relabel (σ : Perm6) (row : Row) :
    (relabelRow σ row).beta = row.beta.map σ := by
  simp only [Row.beta, relabelRow_lastState]
  rw [← relabelPerm_Rinv, permWord_relabel]
  simp

theorem RowCompatible_relabel_iff (σ : Perm6) (x y : Row) :
    RowCompatible (relabelRow σ x) (relabelRow σ y) ↔ RowCompatible x y := by
  rw [RowCompatible, beta_relabel]
  change x.beta.map σ = (alpha y.start).map σ ↔ _
  exact List.map_inj_right σ.injective

theorem fBlock_relabel (σ p : Perm6) :
    (fBlock p).map (relabelPerm σ).toEmbedding =
      fBlock (relabelPerm σ p) := by
  ext q
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, fBlock, finiteOrbit,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (relabelPerm_F_iterate σ p i).symm⟩
  · rintro ⟨i, hi, hq⟩
    refine ⟨(F^[i]) p, ⟨i, hi, rfl⟩, ?_⟩
    exact (relabelPerm_F_iterate σ p i).trans hq

theorem rClass_relabel (σ p : Perm6) :
    (rClass p).map (relabelPerm σ).toEmbedding =
      rClass (relabelPerm σ p) := by
  ext q
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, rClass, finiteOrbit,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (relabelPerm_R_iterate σ p i).symm⟩
  · rintro ⟨i, hi, hq⟩
    refine ⟨(R^[i]) p, ⟨i, hi, rfl⟩, ?_⟩
    exact (relabelPerm_R_iterate σ p i).trans hq

theorem rowBlock_relabel (σ : Perm6) (row : Row) :
    row.block.map (relabelPerm σ).toEmbedding = (relabelRow σ row).block := by
  exact fBlock_relabel σ row.start

theorem rowClassMask_relabel (σ : Perm6) (row : Row) :
    row.classMask.map
        (Finset.mapEmbedding (relabelPerm σ).toEmbedding).toEmbedding =
      (relabelRow σ row).classMask := by
  ext C
  simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply, Row.classMask, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨D, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨i, by simpa using hi, ?_⟩
    change rClass ((F^[i]) (relabelPerm σ row.start)) =
      (rClass ((F^[i]) row.start)).map (relabelPerm σ).toEmbedding
    rw [← relabelPerm_F_iterate, ← rClass_relabel]
  · rintro ⟨i, hi, hC⟩
    refine ⟨rClass ((F^[i]) row.start), ⟨i, by simpa using hi, rfl⟩, ?_⟩
    rw [rClass_relabel, relabelPerm_F_iterate]
    exact hC

theorem RowDisjoint_relabel_iff (σ : Perm6) (x y : Row) :
    RowDisjoint (relabelRow σ x) (relabelRow σ y) ↔ RowDisjoint x y := by
  unfold RowDisjoint
  rw [← rowBlock_relabel σ x, ← rowBlock_relabel σ y,
    ← rowClassMask_relabel σ x, ← rowClassMask_relabel σ y,
    (Finset.map_injective (relabelPerm σ).toEmbedding).ne_iff,
    Finset.disjoint_map]

@[simp] theorem relabelRow_fullRow (σ p : Perm6) :
    relabelRow σ (fullRow p) = fullRow (relabelPerm σ p) := rfl

@[simp] theorem relabelRow_resetRow (σ p : Perm6) (l : Fin 3) :
    relabelRow σ (resetRow p l) = resetRow (relabelPerm σ p) l := rfl

theorem compatibleTrail_map_relabel_iff (σ : Perm6) (rows : List Row) :
    CompatibleTrail (rows.map (relabelRow σ)) ↔ CompatibleTrail rows := by
  unfold CompatibleTrail
  constructor
  · rintro ⟨hchain, hpair⟩
    refine ⟨(List.isChain_map (relabelRow σ)).mp hchain |>.imp ?_,
      (List.pairwise_map.mp hpair).imp ?_⟩
    · intro x y hxy
      exact (RowCompatible_relabel_iff σ x y).mp hxy
    · intro x y hxy
      exact (RowDisjoint_relabel_iff σ x y).mp hxy
  · rintro ⟨hchain, hpair⟩
    refine ⟨(List.isChain_map (relabelRow σ)).mpr (hchain.imp ?_),
      List.pairwise_map.mpr (hpair.imp ?_)⟩
    · intro x y hxy
      exact (RowCompatible_relabel_iff σ x y).mpr hxy
    · intro x y hxy
      exact (RowDisjoint_relabel_iff σ x y).mpr hxy

/-- The two equivalent full-row mask definitions used by `Row` and by the
pre-existing full-successor theorem agree. -/
theorem fullRow_classMask_eq_fullClassMask (p : Perm6) :
    (fullRow p).classMask = fullClassMask p := by
  native_decide +revert

theorem full_pair_of_compatibleTrail_cons
    (p q : Perm6) (tail : List Row)
    (h : CompatibleTrail (fullRow p :: fullRow q :: tail)) :
    FullCompatibleDisjoint p q := by
  rcases h with ⟨hchain, hpair⟩
  have hcompat : RowCompatible (fullRow p) (fullRow q) := by
    exact (List.isChain_cons_cons.mp hchain).1
  have hhead := (List.pairwise_cons.mp hpair).1
  have hdisjoint : RowDisjoint (fullRow p) (fullRow q) :=
    hhead (fullRow q) (by simp)
  unfold FullCompatibleDisjoint
  constructor
  · exact hcompat
  · rw [← fullRow_classMask_eq_fullClassMask,
      ← fullRow_classMask_eq_fullClassMask]
    exact hdisjoint.2

/-- Kernel-visible finite core of pruning rule P2, with the full rows on the
left of the reset. -/
theorem no_four_fulls_then_reset_normalized : ∀ (q : Perm6) (l : Fin 3),
    ¬ CompatibleTrail
      [ fullRow 1,
        fullRow (G 1),
        fullRow (G (G 1)),
        fullRow (G (G (G 1))),
        resetRow q l ] := by
  native_decide

/-- Kernel-visible finite core of pruning rule P2, with the reset on the
left of the full rows. -/
theorem no_reset_then_four_fulls_normalized : ∀ (q : Perm6) (l : Fin 3),
    ¬ CompatibleTrail
      [ resetRow q l,
        fullRow 1,
        fullRow (G 1),
        fullRow (G (G 1)),
        fullRow (G (G (G 1))) ] := by
  native_decide

/-- Four consecutive full rows cannot be followed by an ordinary reset row.
This is one orientation of the manuscript's pruning rule P2. -/
theorem no_four_fulls_then_reset
    (p₀ p₁ p₂ p₃ q : Perm6) (l : Fin 3)
    (htrail : CompatibleTrail
      [fullRow p₀, fullRow p₁, fullRow p₂, fullRow p₃, resetRow q l]) :
    False := by
  have h₀₁ : FullCompatibleDisjoint p₀ p₁ :=
    full_pair_of_compatibleTrail_cons p₀ p₁ _ htrail
  have htail₁ : CompatibleTrail
      [fullRow p₁, fullRow p₂, fullRow p₃, resetRow q l] :=
    ⟨htrail.1.tail, htrail.2.tail⟩
  have h₁₂ : FullCompatibleDisjoint p₁ p₂ :=
    full_pair_of_compatibleTrail_cons p₁ p₂ _ htail₁
  have htail₂ : CompatibleTrail
      [fullRow p₂, fullRow p₃, resetRow q l] :=
    ⟨htail₁.1.tail, htail₁.2.tail⟩
  have h₂₃ : FullCompatibleDisjoint p₂ p₃ :=
    full_pair_of_compatibleTrail_cons p₂ p₃ _ htail₂
  have e₁ : p₁ = G p₀ := (full_block_successor p₀ p₁).mp h₀₁
  have e₂ : p₂ = G (G p₀) := by
    rw [(full_block_successor p₁ p₂).mp h₁₂, e₁]
  have e₃ : p₃ = G (G (G p₀)) := by
    rw [(full_block_successor p₂ p₃).mp h₂₃, e₂]
  subst p₁
  subst p₂
  subst p₃
  have hmapped := (compatibleTrail_map_relabel_iff p₀.symm _).mpr htrail
  simp only [List.map_cons, List.map_nil, relabelRow_fullRow,
    relabelRow_resetRow, relabelPerm_G, relabelPerm_self_symm] at hmapped
  exact no_four_fulls_then_reset_normalized (relabelPerm p₀.symm q) l hmapped

/-- An ordinary reset row cannot be followed by four consecutive full rows.
This is the other orientation of the manuscript's pruning rule P2. -/
theorem no_reset_then_four_fulls
    (q p₀ p₁ p₂ p₃ : Perm6) (l : Fin 3)
    (htrail : CompatibleTrail
      [resetRow q l, fullRow p₀, fullRow p₁, fullRow p₂, fullRow p₃]) :
    False := by
  have htail₀ : CompatibleTrail
      [fullRow p₀, fullRow p₁, fullRow p₂, fullRow p₃] :=
    ⟨htrail.1.tail, htrail.2.tail⟩
  have h₀₁ : FullCompatibleDisjoint p₀ p₁ :=
    full_pair_of_compatibleTrail_cons p₀ p₁ _ htail₀
  have htail₁ : CompatibleTrail [fullRow p₁, fullRow p₂, fullRow p₃] :=
    ⟨htail₀.1.tail, htail₀.2.tail⟩
  have h₁₂ : FullCompatibleDisjoint p₁ p₂ :=
    full_pair_of_compatibleTrail_cons p₁ p₂ _ htail₁
  have htail₂ : CompatibleTrail [fullRow p₂, fullRow p₃] :=
    ⟨htail₁.1.tail, htail₁.2.tail⟩
  have h₂₃ : FullCompatibleDisjoint p₂ p₃ :=
    full_pair_of_compatibleTrail_cons p₂ p₃ _ htail₂
  have e₁ : p₁ = G p₀ := (full_block_successor p₀ p₁).mp h₀₁
  have e₂ : p₂ = G (G p₀) := by
    rw [(full_block_successor p₁ p₂).mp h₁₂, e₁]
  have e₃ : p₃ = G (G (G p₀)) := by
    rw [(full_block_successor p₂ p₃).mp h₂₃, e₂]
  subst p₁
  subst p₂
  subst p₃
  have hmapped := (compatibleTrail_map_relabel_iff p₀.symm _).mpr htrail
  simp only [List.map_cons, List.map_nil, relabelRow_fullRow,
    relabelRow_resetRow, relabelPerm_G, relabelPerm_self_symm] at hmapped
  exact no_reset_then_four_fulls_normalized (relabelPerm p₀.symm q) l hmapped

end Superperm6.Section57Closure
