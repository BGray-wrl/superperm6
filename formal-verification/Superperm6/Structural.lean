import Superperm6.Orbit
import Superperm6.Euler
import Superperm6.Registry

/-!
# Route-to-registry structural counts

This file carries a normalized light Hamilton route through the frontier
lift and the quotient-graph rank calculation.  It deliberately separates
those fully combinatorial facts from the later permutation-map/fragmentation
step.
-/

namespace Superperm6

/-- The numerical structural data obtained before invoking the
permutation-map face calculation. -/
structure RouteStructuralCounts (route : List Perm6)
    (hroute : IsHamiltonianRoute route) where
  r : ℕ
  q : ℕ
  p : ℕ
  M : ℕ
  k : ℕ
  m : ℕ
  a : ℕ
  b : ℕ
  eta : ℕ
  runStart_card : (runStartSet route).card = 120 + r
  chainStart_card : (chainStartSet route).card = q
  M_route : M = (touchedBlocks route).card
  k_route : k = rotationComponentCount route hroute
  frontier : r + q + p = 29
  p_pos : 1 ≤ p
  p_le_q : p ≤ q
  M_eq : M = 24 + m
  k_eq : k = 24 + m - r + a
  q_eq : q = k + b
  p_eq : p = eta + 1
  defect_four : m + a + b + eta = 4
  a_le_r : a ≤ r
  r_le_five_m : r ≤ 5 * m
  k_le_M : k ≤ M
  k_le_q : k ≤ q

/-- Every normalized Hamilton route of weight at most 865 supplies all of
the Section 4 counts through `D=4`, before the face-fragmentation identity. -/
theorem routeStructuralCounts_of_weight_at_most_865 {route : List Perm6}
    (hroute : IsHamiltonianRoute route)
    (hnormal : IsNormalizedRoute route)
    (hweight : routeWeight route ≤ 865) :
    Nonempty (RouteStructuralCounts route hroute) := by
  obtain ⟨x, hadm, hloss, hx1, hx2, _hx3, _hx4, _hcap⟩ :=
    cheap_cover_profile_of_weight_at_most_865 hroute hweight
  have horbit := route_profile_orbit_inequality hroute hnormal x hadm hx1 hx2
  have hadm' := hadm
  rcases hadm' with ⟨hr600, hp0pos, hp0q, hqbound⟩
  have hloss' : x.r + x.q + x.p ≤ 29 := by
    dsimp [CheapCoverProfile.loss] at hloss
    omega
  let delta := 29 - (x.r + x.q + x.p)
  let pFront := x.p + delta
  have hlift := frontier_lift_arithmetic hp0pos hp0q hloss' horbit
  have hfront : x.r + x.q + pFront = 29 := by
    dsimp [pFront, delta]
    exact hlift.2.1
  have hpFrontPos : 1 ≤ pFront := by
    dsimp [pFront]
    omega
  have hpFrontQ : pFront ≤ x.q := by
    dsimp [pFront, delta]
    omega
  let M := (touchedBlocks route).card
  let k := rotationComponentCount route hroute
  have hsCard0 := runStartSet_card hroute
  have hcCard0 := chainStartSet_card hroute
  have hpart := route_edge_count_partition hroute.1
  have hlen := hamiltonian_route_length hroute
  have hsCard : (runStartSet route).card = 120 + x.r := by
    dsimp [CheapCoverProfile.admissible] at hadm
    omega
  have hcCard : (chainStartSet route).card = x.q := by
    dsimp [CheapCoverProfile.admissible] at hadm
    omega
  have hfit0 := runStartSet_card_le_five_mul_touchedBlocks route
  have hfit : 120 + x.r ≤ 5 * M := by
    dsimp [M]
    omega
  have hKQ0 := rotationComponentCount_le_chains hroute hnormal
  have hKQ : k ≤ x.q := by
    dsimp [k]
    omega
  have hKM0 := rotationComponentCount_le_touchedBlocks hroute
  have hKM : k ≤ M := by
    dsimp [k, M]
    exact hKM0
  have hMRank0 := touchedBlocks_card_le_run_excess_add_components hroute
  have hMRank : M ≤ x.r + k := by
    dsimp [M, k]
    omega
  have hM24 : 24 ≤ M := by omega
  let m := M - 24
  let a := x.r - (M - k)
  let b := x.q - k
  let eta := pFront - 1
  have hMkR : M - k ≤ x.r := by omega
  have hMeq : M = 24 + m := by
    dsimp [m]
    omega
  have hkeq : k = 24 + m - x.r + a := by
    dsimp [m, a]
    omega
  have hqeq : x.q = k + b := by
    dsimp [b]
    omega
  have hpeq : pFront = eta + 1 := by
    dsimp [eta]
    omega
  have hdefect : m + a + b + eta = 4 := by
    exact defect_four_identity hkeq hqeq hpeq hfront (by omega)
  have haR : a ≤ x.r := by
    dsimp [a]
    omega
  have hrm : x.r ≤ 5 * m := by
    dsimp [m]
    omega
  let z : RouteStructuralCounts route hroute :=
    { r := x.r
      q := x.q
      p := pFront
      M := M
      k := k
      m := m
      a := a
      b := b
      eta := eta
      runStart_card := hsCard
      chainStart_card := hcCard
      M_route := rfl
      k_route := rfl
      frontier := hfront
      p_pos := hpFrontPos
      p_le_q := hpFrontQ
      M_eq := hMeq
      k_eq := hkeq
      q_eq := hqeq
      p_eq := hpeq
      defect_four := hdefect
      a_le_r := haR
      r_le_five_m := hrm
      k_le_M := hKM
      k_le_q := hKQ }
  exact ⟨z⟩

/-- The remaining mathematical content of (4.6)--(4.8), stated on the
already extracted route counts. -/
def RouteStructuralCounts.HasFaceFragmentation
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) : Prop :=
  ∃ g h : ℕ, 2 * g ≤ z.a ∧ z.b + 2 * g = z.a + h

/-- The exact interface needed from the route-specific construction of
`F`, `A`, and `T=F*A`.  The generic Euler theorem itself is already proved
in `Euler.lean`; the only cover-specific condition here is that every
product cycle contributes at least one cost-one/two chain. -/
theorem hasFaceFragmentation_of_permutationMap
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute)
    {E : Type*} [Fintype E] [DecidableEq E]
    (P Q : Equiv.Perm E)
    (hcard : Fintype.card E = 5 * z.M)
    (hP : permCycleCount P = z.M)
    (hQ : permCycleCount Q = 120 + (5 * z.m - z.r))
    (hcomponents : incidenceComponentCount P Q = z.k)
    (hproductChains : permCycleCount (P * Q) ≤ z.q) :
    z.HasFaceFragmentation := by
  obtain ⟨g, hEuler⟩ := permutationMapEulerFormula P Q
  have hkProduct := incidence_components_le_product_cycles P Q
  have hD := z.defect_four
  have hMeq := z.M_eq
  have hkeq := z.k_eq
  have hqeq := z.q_eq
  have hrm := z.r_le_five_m
  let cT := permCycleCount (P * Q)
  have hface : cT + 2 * g = z.k + z.a := by
    dsimp [cT]
    rw [hP, hQ, hcard, hcomponents] at hEuler
    omega
  have hga : 2 * g ≤ z.a := by
    dsimp [cT] at hface
    rw [hcomponents] at hkProduct
    omega
  let h := z.q - cT
  refine ⟨g, h, hga, ?_⟩
  have hcq : cT ≤ z.q := hproductChains
  dsimp [h]
  omega

/-- Once the face-fragmentation relation is available, the data lands in
exactly one of the finite registry cases checked in `Registry.lean`. -/
theorem registryCandidate_of_faceFragmentation
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute)
    (hface : z.HasFaceFragmentation) :
    ∃ c : RegistryCandidate, c.valid ∧
      c.family.m.val = z.m ∧
      c.family.a.val = z.a ∧
      c.family.b.val = z.b ∧
      c.family.eta.val = z.eta ∧
      c.r.val = z.r := by
  obtain ⟨g, h, hgenus, hfaces⟩ := hface
  have hD := z.defect_four
  have haR := z.a_le_r
  have hrm := z.r_le_five_m
  have hm : z.m < 5 := by omega
  have ha : z.a < 5 := by omega
  have hb : z.b < 5 := by omega
  have heta : z.eta < 5 := by omega
  have hg : g < 5 := by omega
  have hh : h < 5 := by omega
  have hr : z.r < 21 := by omega
  let family : StructuralFamily :=
    { m := ⟨z.m, hm⟩
      a := ⟨z.a, ha⟩
      b := ⟨z.b, hb⟩
      eta := ⟨z.eta, heta⟩
      g := ⟨g, hg⟩
      h := ⟨h, hh⟩ }
  have hfamily : family.valid := by
    dsimp [StructuralFamily.valid, family]
    exact ⟨z.defect_four, hgenus, hfaces, z.a_le_r.trans z.r_le_five_m⟩
  let c : RegistryCandidate := ⟨family, ⟨z.r, hr⟩⟩
  have hcvalid : c.valid := by
    dsimp [RegistryCandidate.valid, c]
    refine ⟨hfamily, z.a_le_r, z.r_le_five_m, ?_⟩
    intro hm0
    change z.m = 0 at hm0
    omega
  exact ⟨c, hcvalid, rfl, rfl, rfl, rfl, rfl⟩

end Superperm6
