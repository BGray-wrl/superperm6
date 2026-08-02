import Section57Closure.M0Route
import Section57Closure.M0Certificate
import Section57Closure.FiniteTrailSearch

/-!
# Split interface for the Section 5--7 closure

This file records the exact decomposition of the former lower-bound boundary.
The two propositions defined here are proved in `M0Bridge.lean` and
`PositiveM.lean`, then assembled by `Superperm6.LowerBoundBoundary`.
-/

namespace Superperm6.Section57Closure

open Superperm6

/-- The `m = 0` half of the lower-bound obligation, stated here without proof
so that the split is recorded independently of it.  Proved in `M0Bridge.lean`
as `m0CoverBridge`. -/
def M0CoverBridge : Prop :=
  ∀ (route : List Perm6) (hroute : IsHamiltonianRoute route)
    (c : RegistryCandidate),
    RouteRealizesRegistryCandidate route hroute c →
    c.family.m.val = 0 → Nonempty M0FullTrailCover

/-- Once the exact macrotrail bridge is supplied, no realized `m = 0`
registry candidate can exist. -/
theorem no_realized_m0_candidate_of_bridge (hbridge : M0CoverBridge) :
    ¬ ∃ (route : List Perm6) (hroute : IsHamiltonianRoute route)
      (c : RegistryCandidate),
      RouteRealizesRegistryCandidate route hroute c ∧ c.family.m.val = 0 := by
  rintro ⟨route, hroute, c, hrealized, hm⟩
  exact no_m0FullTrailCover (hbridge route hroute c hrealized hm)

/-- The positive-hole half of the same obligation, likewise stated here
without proof.  Proved in `PositiveM.lean` as `positiveMElimination`. -/
def PositiveMElimination : Prop :=
  ¬ ∃ (route : List Perm6) (hroute : IsHamiltonianRoute route)
    (c : RegistryCandidate),
    RouteRealizesRegistryCandidate route hroute c ∧ 0 < c.family.m.val

/-- Exact decomposition of the former monolithic boundary into the `m = 0`
cover bridge and the positive-hole elimination. -/
theorem no_realized_registry_candidate_of_split_boundary
    (hbridge : M0CoverBridge) (hpositive : PositiveMElimination) :
    ¬ ∃ (route : List Perm6) (hroute : IsHamiltonianRoute route)
      (c : RegistryCandidate),
      RouteRealizesRegistryCandidate route hroute c := by
  rintro ⟨route, hroute, c, hrealized⟩
  rcases Nat.eq_zero_or_pos c.family.m.val with hm | hm
  · exact no_realized_m0_candidate_of_bridge hbridge
      ⟨route, hroute, c, hrealized, hm⟩
  · exact hpositive ⟨route, hroute, c, hrealized, hm⟩

end Superperm6.Section57Closure
