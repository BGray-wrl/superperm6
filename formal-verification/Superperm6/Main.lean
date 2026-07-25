import Superperm6.Witness
import Superperm6.LowerBoundBoundary

namespace Superperm6

/-- The no-light-route statement is not merely sufficient for the desired
lower bound: the fully verified path formulation makes the two propositions
equivalent. -/
theorem lower_bound_iff_no_light_route :
    (∀ w : Word, IsSuperpermutation w → 872 ≤ w.length) ↔
    ¬ ∃ route : List Perm6,
      IsHamiltonianRoute route ∧ routeWeight route ≤ 865 := by
  constructor
  · intro hlower
    rintro ⟨route, hroute, hweight⟩
    obtain ⟨w, hw, hlength⟩ := word_of_hamiltonian_route hroute
    have := hlower w hw
    omega
  · intro hroute w hw
    by_contra hshort
    have hlength : w.length ≤ 6 + 865 := by omega
    exact hroute ((exact_path_formulation 865).mp ⟨w, hw, hlength⟩)

/-- Lower bound derived mechanically from the exclusion of light Hamilton
routes and the verified exact path formulation. -/
theorem lower_bound_from_boundary :
    ∀ w : Word, IsSuperpermutation w → 872 ≤ w.length := by
  exact lower_bound_iff_no_light_route.mpr
    no_hamiltonian_route_of_weight_at_most_865

/-- The manuscript's main theorem: `s(6) = 872`.  Both halves are proved --
the upper bound from the explicit witness, the lower bound through
`no_realized_registry_candidate`, which is itself proved from the `m = 0`
cover bridge and the positive-`m` eliminations.  The statement has no
hypotheses, and no declaration it rests on is admitted. -/
theorem main_theorem : IsMinimumLength 872 :=
  ⟨verified_upper_bound, lower_bound_from_boundary⟩

end Superperm6
