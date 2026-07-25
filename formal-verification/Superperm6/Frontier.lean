import Superperm6.Basic

/-!
# Cheap-cover and frontier arithmetic

This file checks the numerical parts of Sections 2--4 independently of the
unformalized graph-to-row reduction.  Hypotheses such as the quotient rank
bound are stated explicitly, and all consequences are proved in Lean.
-/

namespace Superperm6

/-- `ceil (r / 5)` for a natural number `r`. -/
def ceilDivFive (r : ℕ) : ℕ := (r + 4) / 5

/-- The arithmetic core of the orbit inequality (3.2). -/
theorem orbit_inequality_of_counts {r q M k : ℕ}
    (selected_fit : 120 + r ≤ 5 * M)
    (quotient_rank : M ≤ r + k)
    (components_le_chains : k ≤ q) :
    24 + ceilDivFive r ≤ r + q := by
  simp only [ceilDivFive]
  omega

/-- Equations (2.3)--(2.4), with every natural subtraction guarded by the
corresponding combinatorial inequality. -/
theorem capped_length_identity {r q p : ℕ}
    (hr : r ≤ 600) (hq : q ≤ 120 + r) (hp : p ≤ q) (hp1 : 1 ≤ p) :
    6 + (600 - r) + 2 * (120 + r - q) + 3 * (q - p) + 4 * (p - 1) =
      842 + r + q + p := by
  omega

theorem capped_at_most_871_iff_loss {r q p : ℕ} :
    842 + r + q + p ≤ 871 ↔ 120 + r + q + p ≤ 149 := by
  omega

theorem loss_at_most_149_iff {r q p : ℕ} :
    120 + r + q + p ≤ 149 ↔ r + q + p ≤ 29 := by
  omega

/-- Numerical content of the frontier-lift proof.  The number of deletions
`29-(r+q+p)` never exceeds the available `q-p` cost-three edges. -/
theorem frontier_lift_arithmetic {r q p : ℕ}
    (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hloss : r + q + p ≤ 29)
    (horbit : 24 + ceilDivFive r ≤ r + q) :
    let δ := 29 - (r + q + p)
    δ ≤ q - p ∧
    r + q + (p + δ) = 29 ∧
    7 ≤ (q - p) - δ := by
  dsimp
  have hr : r ≤ 20 := by
    simp only [ceilDivFive] at horbit
    omega
  interval_cases r <;> norm_num [ceilDivFive] at horbit ⊢ <;> omega

theorem frontier_r_le_twenty {r q p : ℕ}
    (hp1 : 1 ≤ p) (hloss : r + q + p ≤ 29)
    (horbit : 24 + ceilDivFive r ≤ r + q) : r ≤ 20 := by
  simp only [ceilDivFive] at horbit
  omega

theorem frontier_p_bound {r q p : ℕ}
    (hfrontier : r + q + p = 29)
    (horbit : 24 + ceilDivFive r ≤ r + q) :
    p ≤ 5 - ceilDivFive r := by
  simp only [ceilDivFive] at horbit ⊢
  omega

/-! ## Direct reconstruction of the manuscript's finite profile counts -/

/-- Every profile of loss at most 149 has `r,q,p < 30`; using `Fin 30`
makes the exhaustive count tiny and leaves the bound visible in the type. -/
structure BoundedProfile where
  r : Fin 30
  q : Fin 30
  p : Fin 30
  deriving DecidableEq, Fintype

def BoundedProfile.admissible (x : BoundedProfile) : Prop :=
  1 ≤ x.p.val ∧
  x.p.val ≤ x.q.val ∧
  x.q.val ≤ 120 + x.r.val ∧
  x.r.val + x.q.val + x.p.val ≤ 29 ∧
  24 + ceilDivFive x.r.val ≤ x.r.val + x.q.val

instance (x : BoundedProfile) : Decidable x.admissible :=
  inferInstanceAs (Decidable
    (1 ≤ x.p.val ∧ x.p.val ≤ x.q.val ∧ x.q.val ≤ 120 + x.r.val ∧
      x.r.val + x.q.val + x.p.val ≤ 29 ∧
      24 + ceilDivFive x.r.val ≤ x.r.val + x.q.val))

def admissibleProfiles : Finset BoundedProfile :=
  Finset.univ.filter BoundedProfile.admissible

def BoundedProfile.loss (x : BoundedProfile) : ℕ :=
  120 + x.r.val + x.q.val + x.p.val

def profilesAtLoss (ell : ℕ) : Finset BoundedProfile :=
  admissibleProfiles.filter fun x => x.loss = ell

def frontierProfiles : Finset BoundedProfile := profilesAtLoss 149

theorem admissible_profile_count : admissibleProfiles.card = 115 := by
  native_decide

theorem profile_count_loss_145 : (profilesAtLoss 145).card = 1 := by native_decide
theorem profile_count_loss_146 : (profilesAtLoss 146).card = 7 := by native_decide
theorem profile_count_loss_147 : (profilesAtLoss 147).card = 18 := by native_decide
theorem profile_count_loss_148 : (profilesAtLoss 148).card = 34 := by native_decide
theorem profile_count_loss_149 : frontierProfiles.card = 55 := by native_decide

theorem no_admissible_profiles_below_145 :
    ∀ x ∈ admissibleProfiles, 145 ≤ x.loss := by
  native_decide

/-- The exhaustive count and the analytic frontier lift agree: every
admissible profile can have `p` increased to a frontier value. -/
theorem bounded_profile_frontier_lift (x : BoundedProfile) (hx : x.admissible) :
    ∃ p' : ℕ,
      x.p.val ≤ p' ∧
      x.r.val + x.q.val + p' = 29 ∧
      1 ≤ p' ∧ p' ≤ x.q.val := by
  rcases hx with ⟨hp1, hpq, _hqbound, hloss, horbit⟩
  let δ := 29 - (x.r.val + x.q.val + x.p.val)
  refine ⟨x.p.val + δ, by omega, ?_, by omega, ?_⟩
  · have h := frontier_lift_arithmetic hp1 hpq hloss horbit
    simpa [δ] using h.2.1
  · have h := frontier_lift_arithmetic hp1 hpq hloss horbit
    omega

/-- Algebra behind the defect equation `D=4`. -/
theorem defect_four_identity {r q p m a b eta k : ℕ}
    (hk : k = 24 + m - r + a)
    (hq : q = k + b)
    (hp : p = eta + 1)
    (hfrontier : r + q + p = 29)
    (hr : r ≤ 24 + m) :
    m + a + b + eta = 4 := by
  omega

/-- Algebraic consequence of the Euler face count and the definition of
`h`; this is equation (4.8), conditional on those two structural inputs. -/
theorem face_fragmentation_identity {q k a b g h cT : ℕ}
    (hq : q = k + b)
    (hfaces : cT = k + a - 2 * g)
    (hgenus : 2 * g ≤ k + a)
    (hga : 2 * g ≤ a)
    (hh : h = q - cT)
    (hc : cT ≤ q) : b = a - 2 * g + h := by
  omega

end Superperm6
