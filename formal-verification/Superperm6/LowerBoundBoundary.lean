import Superperm6.Section5Core
import Superperm6.Consequences
import Section57Closure.M0Bridge
import Section57Closure.PositiveM

/-!
# The single lower-bound verification boundary after Section 4

Normalization, cheap-cover extraction, the orbit/frontier bounds, the
route-specific permutation map, Euler reduction, and exact 152-case registry
are verified before this file.  The hole-free cover bridge and the
positive-hole capacity/template/payload eliminations now close the boundary.
-/

namespace Superperm6

/-- None of the exact registry cases realized by an actual route survives
the Section 5--7 bridge and exhaustive eliminations. -/
theorem no_realized_registry_candidate :
    ¬ ∃ (route : List Perm6) (hroute : IsHamiltonianRoute route)
      (c : RegistryCandidate),
      RouteRealizesRegistryCandidate route hroute c := by
  exact
    Section57Closure.no_realized_registry_candidate_of_split_boundary
      Section57Closure.m0CoverBridge
      Section57Closure.positiveMElimination

/-- The no-normalized-light-route proposition follows from the verified
route-to-registry theorem and the elimination boundary. -/
theorem no_normalized_hamiltonian_route_of_weight_at_most_865 :
    ¬ ∃ route : List Perm6,
      IsHamiltonianRoute route ∧ IsNormalizedRoute route ∧
      routeWeight route ≤ 865 := by
  rintro ⟨route, hroute, hnormal, hweight⟩
  obtain ⟨c, hc⟩ := normalized_light_route_realizes_registryCandidate
    hroute hnormal hweight
  exact no_realized_registry_candidate ⟨route, hroute, c, hc⟩

/-- The original no-light-route statement follows from normalization and
the verified boundary. -/
theorem no_hamiltonian_route_of_weight_at_most_865 :
    ¬ ∃ route : List Perm6,
      IsHamiltonianRoute route ∧ routeWeight route ≤ 865 := by
  rintro ⟨route, hroute, hweight⟩
  obtain ⟨normalized, hnormalized, hnormal, hnormalizedWeight⟩ :=
    normalized_route_of_weight_at_most hroute hweight
  exact no_normalized_hamiltonian_route_of_weight_at_most_865
    ⟨normalized, hnormalized, hnormal, hnormalizedWeight⟩

end Superperm6
