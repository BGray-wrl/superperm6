import Superperm6.Section4
import Section57Closure.ResetPhase

/-!
# Route-level facts in the hole-free (`m = 0`) slice

These lemmas reduce the remaining Section 5 bridge for the easiest registry
slice.  Starting from the actual route structural counts, not from a row
certificate, Lean proves that there are no touched holes, that every rotation
class has exactly one run start, and hence that the concrete first-return map
`A` is the identity and `T = F` on touched states.
-/

namespace Superperm6.Section57Closure

open Superperm6

set_option maxHeartbeats 1000000

theorem m0_r_eq_zero {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) : z.r = 0 := by
  have := z.r_le_five_m
  omega

theorem m0_M_eq_twentyFour
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) : z.M = 24 := by
  have := z.M_eq
  omega

theorem m0_a_eq_zero {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) : z.a = 0 := by
  have hr := m0_r_eq_zero z hm
  have ha := z.a_le_r
  omega

theorem m0_k_eq_twentyFour
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) : z.k = 24 := by
  have hk := z.k_eq
  have hr := m0_r_eq_zero z hm
  have ha := m0_a_eq_zero z hm
  omega

theorem m0_q_eq_twentyFour_add_b
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) :
    z.q = 24 + z.b := by
  rw [z.q_eq, m0_k_eq_twentyFour z hm]

theorem m0_eta_add_b_eq_four
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) :
    z.eta + z.b = 4 := by
  have hD := z.defect_four
  have ha := m0_a_eq_zero z hm
  omega

/-- The exact five-trail budget in the manuscript's hole-free argument. -/
theorem m0_p_add_b_eq_five
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) :
    z.p + z.b = 5 := by
  have hp := z.p_eq
  have heta := m0_eta_add_b_eq_four z hm
  omega

theorem m0_runStart_card
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) :
    (runStartSet route).card = 120 := by
  rw [z.runStart_card, m0_r_eq_zero z hm]

theorem m0_baseRunStartSet_eq_univ
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) :
    baseRunStartSet route hroute = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_coe, m0_runStart_card z hm,
    baseRunStartSet_card]

theorem m0_runStart_eq_own_base
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0)
    (s : RunStart route) :
    s = baseRunStart route hroute (rotationClassOf s.1) := by
  have hs : s ∈ baseRunStartSet route hroute := by
    rw [m0_baseRunStartSet_eq_univ z hm]
    simp
  rcases Finset.mem_image.mp hs with ⟨C, _hC, hCs⟩
  have hclass : C = rotationClassOf s.1 := by
    rw [← hCs]
    exact (rotationClassOf_baseRunStart route hroute C).symm
  simpa [hclass] using hCs.symm

/-- In the hole-free slice the actual first-return permutation has singleton
cycles, because the 120 run starts meet the 120 rotation classes exactly
once. -/
theorem m0_runStartPerm_eq_one
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) :
    runStartPerm route = 1 := by
  apply Equiv.ext
  intro s
  rw [runStartPerm_apply]
  have hnext := m0_runStart_eq_own_base z hm (nextRunStart route s)
  have hs := m0_runStart_eq_own_base z hm s
  have hclass : rotationClassOf (nextRunStart route s).1 =
      rotationClassOf s.1 := by
    apply Subtype.ext
    exact nextRunStart_same_rClass route s
  calc
    nextRunStart route s =
        baseRunStart route hroute (rotationClassOf (nextRunStart route s).1) := hnext
    _ = baseRunStart route hroute (rotationClassOf s.1) := congrArg _ hclass
    _ = s := hs.symm
    _ = (1 : Equiv.Perm (RunStart route)) s := rfl

theorem m0_runStarts_eq_of_same_rClass
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0)
    (s t : RunStart route) (hst : rClass s.1 = rClass t.1) : s = t := by
  have hclass : rotationClassOf s.1 = rotationClassOf t.1 := by
    apply Subtype.ext
    exact hst
  calc
    s = baseRunStart route hroute (rotationClassOf s.1) :=
      m0_runStart_eq_own_base z hm s
    _ = baseRunStart route hroute (rotationClassOf t.1) := congrArg _ hclass
    _ = t := (m0_runStart_eq_own_base z hm t).symm

theorem m0_touchedHole_card_eq_zero
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) :
    Fintype.card (TouchedHole route) = 0 := by
  rw [touchedHole_card, touchedState_card, ← z.M_route,
    m0_M_eq_twentyFour z hm, m0_runStart_card z hm]

/-- There are no holes in the actual touched-state type when `m = 0`. -/
theorem m0_all_touched_selected
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0)
    (p : TouchedState route) : IsSelectedTouched route p := by
  by_contra hp
  let hole : TouchedHole route := ⟨p, hp⟩
  haveI : IsEmpty (TouchedHole route) :=
    Fintype.card_eq_zero_iff.mp (m0_touchedHole_card_eq_zero z hm)
  exact isEmptyElim hole

/-- The concrete extension of `A` to touched states is the identity in the
hole-free slice. -/
theorem m0_touchedAPerm_eq_one
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) :
    touchedAPerm route = 1 := by
  apply Equiv.ext
  intro p
  let s : RunStart route := ⟨p.1, m0_all_touched_selected z hm p⟩
  have hp : p = runStartTouchedState route s := by
    apply Subtype.ext
    rfl
  rw [hp, touchedAPerm_runStartTouchedState, m0_runStartPerm_eq_one z hm]
  rfl

/-- Therefore the actual product permutation `T = F*A` is exactly `F` in
the hole-free registry slice. -/
theorem m0_touchedTPerm_eq_touchedFPerm
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0) :
    touchedTPerm route = touchedFPerm route := by
  rw [touchedTPerm, m0_touchedAPerm_eq_one z hm, mul_one]

/-! ## The touched blocks form an exact rotation-class cover -/

/-- The union of the full masks of all actual touched blocks. -/
noncomputable def touchedFullClassCover (route : List Perm6) :
    Finset (Finset Perm6) :=
  (Finset.univ : Finset (TouchedBlock route)).biUnion fun B =>
    fullClassMask (touchedBlockRepresentative route B)

/-- Every rotation class occurs in a touched full-block mask.  This coverage
fact holds for any Hamilton route; `m = 0` is needed below for disjointness. -/
theorem touchedFullClassCover_eq_allRClasses
    {route : List Perm6} (hroute : IsHamiltonianRoute route) :
    touchedFullClassCover route = allRClasses := by
  apply Finset.Subset.antisymm
  · intro C hC
    simp only [touchedFullClassCover, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hC
    rcases hC with ⟨B, hCB⟩
    rcases Finset.mem_image.mp hCB with ⟨p, _hp, rfl⟩
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
  · intro C hC
    let RC : RotationClass := ⟨C, hC⟩
    let s : RunStart route := baseRunStart route hroute RC
    let B : TouchedBlock route := startBlock s
    simp only [touchedFullClassCover, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    refine ⟨B, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨s.1, ?_, ?_⟩
    · rw [touchedBlockRepresentative_block]
      exact self_mem_fBlock s.1
    · have hclass := rotationClassOf_baseRunStart route hroute RC
      exact congrArg Subtype.val hclass

/-- In the hole-free slice, different touched blocks have disjoint full
rotation-class masks. -/
theorem m0_distinct_touchedBlocks_disjoint_fullClassMasks
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0)
    (B D : TouchedBlock route) (hBD : B ≠ D) :
    Disjoint (fullClassMask (touchedBlockRepresentative route B))
      (fullClassMask (touchedBlockRepresentative route D)) := by
  rw [Finset.disjoint_left]
  intro C hCB hCD
  rcases Finset.mem_image.mp hCB with ⟨x, hxB, hxC⟩
  rcases Finset.mem_image.mp hCD with ⟨y, hyD, hyC⟩
  have hxBlock : fBlock x = B.1 := by
    rw [← touchedBlockRepresentative_block route B]
    exact fBlock_eq_of_mem _ _ hxB
  have hyBlock : fBlock y = D.1 := by
    rw [← touchedBlockRepresentative_block route D]
    exact fBlock_eq_of_mem _ _ hyD
  let xt : TouchedState route := ⟨x, by
    change fBlock x ∈ touchedBlocks route
    rw [hxBlock]
    exact B.2⟩
  let yt : TouchedState route := ⟨y, by
    change fBlock y ∈ touchedBlocks route
    rw [hyBlock]
    exact D.2⟩
  let xs : RunStart route := ⟨x, m0_all_touched_selected z hm xt⟩
  let ys : RunStart route := ⟨y, m0_all_touched_selected z hm yt⟩
  have hclasses : rClass xs.1 = rClass ys.1 := hxC.trans hyC.symm
  have hxy : x = y := congrArg Subtype.val
    (m0_runStarts_eq_of_same_rClass z hm xs ys hclasses)
  apply hBD
  apply Subtype.ext
  rw [← hxBlock, ← hyBlock, hxy]

end Superperm6.Section57Closure
