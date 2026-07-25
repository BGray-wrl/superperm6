import Section57Closure.ResetPhase

/-!
# Fully verified finite end of the `m = 0` elimination

The unresolved route-to-macrotrail bridge is deliberately not assumed here.
Instead this file states the exact finite object that bridge must construct
and proves it impossible: 24 full rows cannot lie on five compatible trails.
-/

namespace Superperm6.Section57Closure

open Superperm6

set_option maxHeartbeats 1000000

private theorem compatibleTrail_prefix {xs ys : List Row}
    (h : CompatibleTrail (xs ++ ys)) : CompatibleTrail xs := by
  have hpref : xs <+: xs ++ ys := ⟨ys, rfl⟩
  exact ⟨h.1.prefix hpref, h.2.sublist hpref.sublist⟩

/-- Five full rows cannot form a finite-model trail.  This packages the
pre-existing `G⁴ = id` argument with the exact generic trail predicate. -/
theorem no_five_full_row_trail
    (p₀ p₁ p₂ p₃ p₄ : Perm6)
    (htrail : CompatibleTrail
      [fullRow p₀, fullRow p₁, fullRow p₂, fullRow p₃, fullRow p₄]) :
    False := by
  have h₀₁ := full_pair_of_compatibleTrail_cons p₀ p₁ _ htrail
  have htail₁ : CompatibleTrail
      [fullRow p₁, fullRow p₂, fullRow p₃, fullRow p₄] :=
    ⟨htrail.1.tail, htrail.2.tail⟩
  have h₁₂ := full_pair_of_compatibleTrail_cons p₁ p₂ _ htail₁
  have htail₂ : CompatibleTrail [fullRow p₂, fullRow p₃, fullRow p₄] :=
    ⟨htail₁.1.tail, htail₁.2.tail⟩
  have h₂₃ := full_pair_of_compatibleTrail_cons p₂ p₃ _ htail₂
  have htail₃ : CompatibleTrail [fullRow p₃, fullRow p₄] :=
    ⟨htail₂.1.tail, htail₂.2.tail⟩
  have h₃₄ := full_pair_of_compatibleTrail_cons p₃ p₄ _ htail₃
  have hhead := (List.pairwise_cons.mp htrail.2).1
  have h₀₄row : RowDisjoint (fullRow p₀) (fullRow p₄) :=
    hhead (fullRow p₄) (by simp)
  have h₀₄ : Disjoint (fullClassMask p₀) (fullClassMask p₄) := by
    rw [← fullRow_classMask_eq_fullClassMask,
      ← fullRow_classMask_eq_fullClassMask]
    exact h₀₄row.2
  exact no_five_pairwise_disjoint_full_rows
    p₀ p₁ p₂ p₃ p₄ h₀₁ h₁₂ h₂₃ h₃₄ h₀₄

/-- Every compatible trail consisting only of full rows has length at most
four. -/
theorem full_row_trail_length_le_four (starts : List Perm6)
    (htrail : CompatibleTrail (starts.map fullRow)) : starts.length ≤ 4 := by
  by_contra hnot
  have hfive : 5 ≤ starts.length := by omega
  rcases starts with _ | ⟨p₀, starts⟩
  · simp at hfive
  rcases starts with _ | ⟨p₁, starts⟩
  · simp at hfive
  rcases starts with _ | ⟨p₂, starts⟩
  · simp at hfive
  rcases starts with _ | ⟨p₃, starts⟩
  · simp at hfive
  rcases starts with _ | ⟨p₄, rest⟩
  · simp at hfive
  apply no_five_full_row_trail p₀ p₁ p₂ p₃ p₄
  apply compatibleTrail_prefix
    (xs := [fullRow p₀, fullRow p₁, fullRow p₂, fullRow p₃,
      fullRow p₄])
    (ys := rest.map fullRow)
  simpa using htrail

/-- The exact output type needed from hole-free cyclic surgery: a list of
linear trails containing 24 full component rows and using at most five
trails. -/
structure M0FullTrailCover where
  trails : List (List Perm6)
  rowCount : (trails.map List.length).sum = 24
  trailCount : trails.length ≤ 5
  compatible : ∀ trail ∈ trails, CompatibleTrail (trail.map fullRow)

private theorem sum_lengths_le_four_mul
    (trails : List (List Perm6))
    (hcompat : ∀ trail ∈ trails, CompatibleTrail (trail.map fullRow)) :
    (trails.map List.length).sum ≤ 4 * trails.length := by
  induction trails with
  | nil => simp
  | cons trail rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have htrail := full_row_trail_length_le_four trail
        (hcompat trail (by simp))
      have hrest : ∀ t ∈ rest, CompatibleTrail (t.map fullRow) := by
        intro t ht
        exact hcompat t (by simp [ht])
      have := ih hrest
      omega

/-- The finite `m = 0` certificate space is empty. -/
theorem no_m0FullTrailCover : ¬ Nonempty M0FullTrailCover := by
  rintro ⟨cover⟩
  have hcapacity := sum_lengths_le_four_mul cover.trails cover.compatible
  rw [cover.rowCount] at hcapacity
  have htrails := cover.trailCount
  omega

end Superperm6.Section57Closure
