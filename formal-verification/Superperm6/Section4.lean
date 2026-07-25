import Superperm6.PermutationMap
import Superperm6.Structural

/-!
# Complete route-to-registry reduction through Section 4

This file supplies the route-specific hypotheses of the generic Euler
calculation using the concrete permutations constructed in
`PermutationMap.lean`.  Thus the defect-four registry is no longer a
conditional arithmetic reduction.
-/

namespace Superperm6

theorem routeStructuralCounts_hasFaceFragmentation
    {route : List Perm6} (hroute : IsHamiltonianRoute route)
    (hnormal : IsNormalizedRoute route)
    (z : RouteStructuralCounts route hroute) :
    z.HasFaceFragmentation := by
  apply hasFaceFragmentation_of_permutationMap z
    (touchedFPerm route) (touchedAPerm route)
  · calc
      Fintype.card (TouchedState route) =
          5 * (touchedBlocks route).card := touchedState_card route
      _ = 5 * z.M := by rw [z.M_route]
  · calc
      permCycleCount (touchedFPerm route) =
          (touchedBlocks route).card := touchedFPerm_cycleCount route
      _ = z.M := z.M_route.symm
  · have hhole := touchedHole_card route
    rw [touchedState_card, ← z.M_route, z.runStart_card] at hhole
    have hhole' : Fintype.card (TouchedHole route) = 5 * z.m - z.r := by
      have hM := z.M_eq
      have hr := z.r_le_five_m
      omega
    rw [touchedAPerm_cycleCount route hroute, hhole']
  · calc
      incidenceComponentCount (touchedFPerm route) (touchedAPerm route) =
          rotationComponentCount route hroute :=
        touchedFA_incidenceComponentCount route hroute
      _ = z.k := z.k_route.symm
  · have hT := touchedTPerm_cycleCount_le_chainStartSet_card hroute hnormal
    rw [z.chainStart_card] at hT
    simpa [touchedTPerm] using hT

/-- Every normalized light Hamilton route lands in one of the exact 152
registry cases printed in the manuscript. -/
theorem normalized_light_route_gives_registryCandidate
    {route : List Perm6} (hroute : IsHamiltonianRoute route)
    (hnormal : IsNormalizedRoute route) (hweight : routeWeight route ≤ 865) :
    ∃ c : RegistryCandidate, c.valid := by
  obtain ⟨z⟩ := routeStructuralCounts_of_weight_at_most_865
    hroute hnormal hweight
  obtain ⟨c, hc, _hm, _ha, _hb, _heta, _hr⟩ :=
    registryCandidate_of_faceFragmentation z
      (routeStructuralCounts_hasFaceFragmentation hroute hnormal z)
  exact ⟨c, hc⟩

/-- Exact route-level meaning of a registry case.  Keeping the route and its
structural counts in this predicate prevents the later finite eliminations
from being confused with the much weaker assertion that the arithmetic case
itself is valid. -/
def RouteRealizesRegistryCandidate (route : List Perm6)
    (hroute : IsHamiltonianRoute route) (c : RegistryCandidate) : Prop :=
  c.valid ∧ ∃ _hnormal : IsNormalizedRoute route,
    routeWeight route ≤ 865 ∧
    ∃ z : RouteStructuralCounts route hroute,
      c.family.m.val = z.m ∧
      c.family.a.val = z.a ∧
      c.family.b.val = z.b ∧
      c.family.eta.val = z.eta ∧
      c.r.val = z.r

/-- A normalized light route realizes an exact, arithmetically valid
registry candidate, with all five displayed parameters identified. -/
theorem normalized_light_route_realizes_registryCandidate
    {route : List Perm6} (hroute : IsHamiltonianRoute route)
    (hnormal : IsNormalizedRoute route) (hweight : routeWeight route ≤ 865) :
    ∃ c : RegistryCandidate, RouteRealizesRegistryCandidate route hroute c := by
  obtain ⟨z⟩ := routeStructuralCounts_of_weight_at_most_865
    hroute hnormal hweight
  obtain ⟨c, hc, hm, ha, hb, heta, hr⟩ :=
    registryCandidate_of_faceFragmentation z
      (routeStructuralCounts_hasFaceFragmentation hroute hnormal z)
  exact ⟨c, hc, hnormal, hweight, z, hm, ha, hb, heta, hr⟩

/-- The same reduction starting from an arbitrary (not initially
normalized) light Hamilton route. -/
theorem light_route_gives_registryCandidate
    {route : List Perm6} (hroute : IsHamiltonianRoute route)
    (hweight : routeWeight route ≤ 865) :
    ∃ normalized : List Perm6,
      IsHamiltonianRoute normalized ∧ IsNormalizedRoute normalized ∧
      routeWeight normalized ≤ 865 ∧
      ∃ c : RegistryCandidate, c.valid := by
  obtain ⟨normalized, hnormalized, hnormal, hnormalizedWeight⟩ :=
    normalized_route_of_weight_at_most hroute hweight
  exact ⟨normalized, hnormalized, hnormal, hnormalizedWeight,
    normalized_light_route_gives_registryCandidate
      hnormalized hnormal hnormalizedWeight⟩

end Superperm6
