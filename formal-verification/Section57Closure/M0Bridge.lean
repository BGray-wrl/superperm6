import Section57Closure.BoundaryReduction
import Superperm6.ChainTrails
import Superperm6.CycleLists
import Superperm6.Surgery

/-!
# The hole-free route-to-cover bridge

Safe cyclic surgery collapses the materialized chains on each `T`-face.
When `m = 0`, every gap is empty and `T = F`, so every surviving face arc
is exactly one full distinguished row.  The cheap-cover profile (rather than
the lifted frontier variable `z.p`) supplies the five-trail budget.
-/

namespace Superperm6.Section57Closure

open Superperm6
open List

set_option maxHeartbeats 2000000

private theorem flatten_perm_of_forall₂_perm
    {α : Type*} {parts parts' : List (List α)}
    (h : List.Forall₂ List.Perm parts parts') :
    List.Perm parts.flatten parts'.flatten := by
  induction h with
  | nil => exact List.Perm.refl []
  | cons hhead _htail ih =>
      simpa using hhead.append ih

private theorem exists_right_of_forall₂_of_mem
    {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | @cons a b as bs hab _htail ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp, hab⟩
      · obtain ⟨y, hy, hxy⟩ := ih hx
        exact ⟨y, by simp [hy], hxy⟩

private theorem lengths_map_map
    {α β : Type*} (f : α → β) (parts : List (List α)) :
    (parts.map (List.map f)).map List.length =
      parts.map List.length := by
  induction parts with
  | nil => rfl
  | cons part parts ih =>
      simp [ih]

private theorem m0_gapLen_eq_zero
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0)
    (c : ChainStart route) :
    gapLen route c = 0 := by
  by_contra hne
  have hpos : 0 < gapLen route c := Nat.pos_of_ne_zero hne
  exact gapFirstHole_is_hole_of_pos route c hpos
    (m0_all_touched_selected z hm (chainGapSource route c))

private theorem m0_gapComplementRow_eq_fullRow
    {route : List Perm6} {hroute : IsHamiltonianRoute route}
    (hnormal : IsNormalizedRoute route)
    (z : RouteStructuralCounts route hroute) (hm : z.m = 0)
    (c : ChainStart route) :
    gapComplementRow (gapFirstHole route c) (gapLenFin route c) =
      fullRow (chainFaceNext route c).1 := by
  apply congrArg₂ Row.mk
  · exact gapComplementRow_start_eq_faceNext hroute hnormal c
  · apply Fin.ext
    simp [gapLenFin, m0_gapLen_eq_zero z hm c]

/-- A realized registry candidate with no holes produces the exact
24-full-row, at-most-five-trail cover ruled out by `M0Certificate`. -/
theorem m0CoverBridge : M0CoverBridge := by
  intro route hroute c hrealized hm
  rcases hrealized with
    ⟨_hcvalid, hnormal, hweight, z, hcm, _hca, _hcb, _hceta, _hcr⟩
  have hmz : z.m = 0 := by omega

  let σ : Equiv.Perm (ChainStart route) := chainFaceNext route
  let faces : List (List (ChainStart route)) := permCycleLists σ
  let trails₀ : List (List (List (ChainStart route))) :=
    (routeChainTrails route).map (List.map fun chain => [chain])

  have hfacesNonempty : ∀ face ∈ faces, face ≠ [] := by
    intro face hface
    exact permCycleLists_nonempty σ hface
  have hfacesNodup : faces.flatten.Nodup :=
    permCycleLists_nodup σ

  have hchainsPerm :
      List.Perm (routeChainTrails route).flatten faces.flatten := by
    have hleft : (routeChainTrails route).flatten.Nodup := by
      rw [routeChainTrails_flatten]
      exact routeChainStarts_nodup hroute
    apply (List.perm_ext_iff_of_nodup hleft hfacesNodup).2
    intro chain
    constructor
    · intro _hchain
      exact permCycleLists_complete σ chain
    · intro _hface
      rw [routeChainTrails_flatten]
      exact routeChainStarts_complete hroute chain
  have htrailsPerm :
      List.Perm trails₀.flatten
        (faces.flatten.map (fun chain => [chain])) := by
    simpa [trails₀] using hchainsPerm.map (fun chain => [chain])

  have htrailsCompat :
      ∀ trail ∈ trails₀,
        trail.IsChain (ArcCompatible (chainAlpha route) (chainBeta route)) := by
    intro singletonTrail hsingletonTrail
    rcases List.mem_map.mp hsingletonTrail with
      ⟨trail, htrail, rfl⟩
    rw [List.isChain_map]
    exact (chainTrails_compat hroute hnormal htrail).imp fun x y hxy => by
      simpa [ArcCompatible, arcStart, arcEnd] using hxy

  obtain ⟨trails', finalArcs, hfinalCompat, hfinalBudget,
      hfinalCount, hfinalPerm, hfinalFaces⟩ :=
    surgery_final (chainAlpha route) (chainBeta route)
      faces trails₀ hfacesNonempty hfacesNodup htrailsPerm htrailsCompat

  have hfacesLength : faces.length = 24 := by
    calc
      faces.length = permCycleCount (chainFaceNext route) := by
        exact permCycleLists_length_eq_cycleCount σ
      _ = permCycleCount (touchedTPerm route) :=
        faces_eq_T_cycles hroute hnormal
      _ = permCycleCount (touchedFPerm route) := by
        rw [m0_touchedTPerm_eq_touchedFPerm z hmz]
      _ = (touchedBlocks route).card := touchedFPerm_cycleCount route
      _ = z.M := z.M_route.symm
      _ = 24 := m0_M_eq_twentyFour z hmz
  have hfacesFlattenLength : faces.flatten.length = z.q := by
    calc
      faces.flatten.length = Fintype.card (ChainStart route) := by
        exact permCycleLists_flatten_length σ
      _ = z.q := chains_card hroute z

  /- The trail budget is derived from the original cheap-cover profile.
  In particular, it never uses the lifted frontier quantity `z.p`. -/
  obtain ⟨x, hadm, hloss, hx1, hx2, _hx3, hx4, _hcap⟩ :=
    cheap_cover_profile_of_weight_at_most_865 hroute hweight
  have hadm' := hadm
  rcases hadm' with ⟨hxrLe, hxpPos, _hxpq, hxqLe⟩
  have hxrZero : x.r = 0 := by
    have hsCard := runStartSet_card hroute
    have hsCardM0 := m0_runStart_card z hmz
    omega
  have hxqEq : x.q = z.q := by
    have hcCard := chainStartSet_card hroute
    have hzCard := z.chainStart_card
    omega
  have horbit :=
    route_profile_orbit_inequality hroute hnormal x hadm hx1 hx2
  have hxqLower : 24 ≤ x.q := by
    dsimp [ceilDivFive] at horbit
    omega
  have htrails₀Le : trails₀.length ≤ x.p := by
    have hcount := chainTrails_count hroute hnormal
    dsimp [trails₀]
    simp only [List.length_map]
    omega
  have htrailCount : trails'.length ≤ 5 := by
    have hbudget := hfinalBudget
    rw [hfacesFlattenLength, hfacesLength, ← hxqEq] at hbudget
    dsimp [CheapCoverProfile.loss] at hloss
    omega

  have hfinalFlattenPerm :
      List.Perm finalArcs.flatten faces.flatten := by
    apply flatten_perm_of_forall₂_perm
    exact hfinalFaces.imp fun arc face h =>
      h.2.perm
  have hfinalFlattenNodup : finalArcs.flatten.Nodup :=
    hfinalFlattenPerm.nodup_iff.mpr hfacesNodup

  have hfinalArcSpec :
      ∀ {arc}, arc ∈ finalArcs →
        ∃ face, face ∈ faces ∧ arc ≠ [] ∧ arc ~r face := by
    intro arc harc
    obtain ⟨face, hface, hspec⟩ :=
      exists_right_of_forall₂_of_mem hfinalFaces harc
    exact ⟨face, hface, hspec.1, hspec.2⟩
  have hfinalArcNe : ∀ {arc}, arc ∈ finalArcs → arc ≠ [] := by
    intro arc harc
    obtain ⟨_face, _hface, harcNe, _hrot⟩ :=
      hfinalArcSpec harc
    exact harcNe
  have hfinalArcsNodup : finalArcs.Nodup :=
    nodup_of_nodup_flatten_of_ne_nil hfinalFlattenNodup
      (fun arc harc => hfinalArcNe harc)
  have htrailsFlattenNodup : trails'.flatten.Nodup :=
    hfinalPerm.nodup_iff.mpr hfinalArcsNodup
  have hfinalPartsDisjoint : finalArcs.Pairwise List.Disjoint :=
    (List.nodup_flatten.mp hfinalFlattenNodup).2

  letI : Inhabited (ChainStart route) :=
    ⟨baseChainStart route hroute⟩
  let arcStartPerm : List (ChainStart route) → Perm6 :=
    fun arc => arc.head!.1

  have hfinalArcWrap :
      ∀ {arc}, arc ∈ finalArcs →
        chainFaceNext route arc.getLast! = arc.head! := by
    intro arc harc
    obtain ⟨face, hface, harcNe, hrot⟩ := hfinalArcSpec harc
    have hwrap := permCycleLists_rotated_wrap σ hface hrot harcNe
    have hlast : arc.getLast! = arc.getLast harcNe :=
      List.getLast!_of_getLast?
        (List.getLast?_eq_getLast_of_ne_nil harcNe)
    have hhead : arc.head! = arc.head harcNe :=
      List.head!_of_head? (List.head?_eq_some_head harcNe)
    calc
      chainFaceNext route arc.getLast! =
          chainFaceNext route (arc.getLast harcNe) :=
        congrArg (chainFaceNext route) hlast
      _ = arc.head harcNe := by simpa [σ] using hwrap
      _ = arc.head! := hhead.symm

  have hfinalArcDistinctFaces :
      ∀ {arc₁ arc₂},
        arc₁ ∈ finalArcs → arc₂ ∈ finalArcs → arc₁ ≠ arc₂ →
        ¬ (chainFaceNext route).SameCycle arc₁.head! arc₂.head! := by
    intro arc₁ arc₂ harc₁ harc₂ hne hsame
    obtain ⟨face₁, hface₁, harc₁Ne, hrot₁⟩ :=
      hfinalArcSpec harc₁
    have harc₂Ne := hfinalArcNe harc₂
    have hhead₁Arc : arc₁.head! ∈ arc₁ :=
      List.head!_mem_self harc₁Ne
    have hhead₁Face : arc₁.head! ∈ face₁ :=
      hrot₁.mem_iff.mp hhead₁Arc
    have hhead₂Face : arc₂.head! ∈ face₁ :=
      mem_of_mem_permCycleLists_of_sameCycle
        (chainFaceNext route) hface₁ hhead₁Face hsame
    have hhead₂Arc₁ : arc₂.head! ∈ arc₁ :=
      hrot₁.mem_iff.mpr hhead₂Face
    have hhead₂Arc₂ : arc₂.head! ∈ arc₂ :=
      List.head!_mem_self harc₂Ne
    have hdisjoint : arc₁.Disjoint arc₂ :=
      hfinalPartsDisjoint.forall
        (fun _ _ h => List.disjoint_comm.mp h)
        harc₁ harc₂ hne
    exact (List.disjoint_left.mp hdisjoint)
      hhead₂Arc₁ hhead₂Arc₂

  have hfinalArcBlocksNe :
      ∀ {arc₁ arc₂},
        arc₁ ∈ finalArcs → arc₂ ∈ finalArcs → arc₁ ≠ arc₂ →
        fBlock arc₁.head!.1 ≠ fBlock arc₂.head!.1 := by
    intro arc₁ arc₂ harc₁ harc₂ hne hblocks
    let u : ChainStart route := arc₁.head!
    let v : ChainStart route := arc₂.head!
    have hvMem : v.1 ∈ fBlock u.1 := by
      rw [hblocks]
      exact self_mem_fBlock v.1
    rcases Finset.mem_image.mp hvMem with ⟨i, _hi, hiF⟩
    have hFpow :
        (touchedFPerm route ^ i) (chainTouchedState route u) =
          chainTouchedState route v := by
      apply Subtype.ext
      rw [touchedFPerm_pow_apply_val]
      exact hiF
    have hFcycle :
        (touchedFPerm route).SameCycle
          (chainTouchedState route u) (chainTouchedState route v) := by
      refine ⟨(i : ℤ), ?_⟩
      rw [zpow_natCast]
      exact hFpow
    have hTcycle :
        (touchedTPerm route).SameCycle
          (chainTouchedState route u) (chainTouchedState route v) := by
      rw [m0_touchedTPerm_eq_touchedFPerm z hmz]
      exact hFcycle
    have hfaceCycle :
        (chainFaceNext route).SameCycle u v :=
      chainFaceNext_sameCycle_of_touchedSameCycle
        route u v hTcycle
    exact hfinalArcDistinctFaces harc₁ harc₂ hne hfaceCycle

  have hfinalArcMasksDisjoint :
      ∀ {arc₁ arc₂},
        arc₁ ∈ finalArcs → arc₂ ∈ finalArcs → arc₁ ≠ arc₂ →
        Disjoint (fullClassMask arc₁.head!.1)
          (fullClassMask arc₂.head!.1) := by
    intro arc₁ arc₂ harc₁ harc₂ hne
    let u : ChainStart route := arc₁.head!
    let v : ChainStart route := arc₂.head!
    let B : TouchedBlock route :=
      touchedStateBlock route (chainTouchedState route u)
    let D : TouchedBlock route :=
      touchedStateBlock route (chainTouchedState route v)
    have hBD : B ≠ D := by
      intro hEq
      apply hfinalArcBlocksNe harc₁ harc₂ hne
      exact congrArg Subtype.val hEq
    have hmasks :=
      m0_distinct_touchedBlocks_disjoint_fullClassMasks
        z hmz B D hBD
    simpa [fullClassMask, B, D, touchedStateBlock, chainTouchedState,
      touchedBlockRepresentative_block] using hmasks

  have hfinalArcRowsDisjoint :
      ∀ {arc₁ arc₂},
        arc₁ ∈ finalArcs → arc₂ ∈ finalArcs → arc₁ ≠ arc₂ →
        RowDisjoint (fullRow (arcStartPerm arc₁))
          (fullRow (arcStartPerm arc₂)) := by
    intro arc₁ arc₂ harc₁ harc₂ hne
    constructor
    · change fBlock arc₁.head!.1 ≠ fBlock arc₂.head!.1
      exact hfinalArcBlocksNe harc₁ harc₂ hne
    · rw [fullRow_classMask_eq_fullClassMask,
        fullRow_classMask_eq_fullClassMask]
      exact hfinalArcMasksDisjoint harc₁ harc₂ hne

  have hfinalArcRowsCompatible :
      ∀ {arc₁ arc₂},
        arc₁ ∈ finalArcs → arc₂ ∈ finalArcs →
        ArcCompatible (chainAlpha route) (chainBeta route) arc₁ arc₂ →
        RowCompatible (fullRow (arcStartPerm arc₁))
          (fullRow (arcStartPerm arc₂)) := by
    intro arc₁ arc₂ harc₁ harc₂ hcompat
    have harc₁Ne := hfinalArcNe harc₁
    have harc₂Ne := hfinalArcNe harc₂
    have hendpoints :
        chainBeta route arc₁.getLast! =
          chainAlpha route arc₂.head! :=
      (arcCompatible_iff_getLast!_head!
        (chainAlpha route) (chainBeta route) harc₁Ne harc₂Ne).mp hcompat
    have hgapRow :
        gapComplementRow
            (gapFirstHole route arc₁.getLast!)
            (gapLenFin route arc₁.getLast!) =
          fullRow arc₁.head!.1 := by
      calc
        gapComplementRow
              (gapFirstHole route arc₁.getLast!)
              (gapLenFin route arc₁.getLast!) =
            fullRow (chainFaceNext route arc₁.getLast!).1 :=
          m0_gapComplementRow_eq_fullRow hnormal z hmz arc₁.getLast!
        _ = fullRow arc₁.head!.1 := by
          rw [hfinalArcWrap harc₁]
    unfold RowCompatible
    calc
      (fullRow (arcStartPerm arc₁)).beta =
          (gapComplementRow
            (gapFirstHole route arc₁.getLast!)
            (gapLenFin route arc₁.getLast!)).beta := by
        rw [hgapRow]
      _ = chainBeta route arc₁.getLast! :=
        gapComplementRow_beta_eq_chainBeta route arc₁.getLast!
      _ = chainAlpha route arc₂.head! := hendpoints
      _ = alpha (fullRow (arcStartPerm arc₂)).start := rfl

  let coverTrails : List (List Perm6) :=
    trails'.map (List.map arcStartPerm)

  have hrowCount :
      (coverTrails.map List.length).sum = 24 := by
    calc
      (coverTrails.map List.length).sum =
          (trails'.map List.length).sum := by
        exact congrArg List.sum
          (lengths_map_map arcStartPerm trails')
      _ = trails'.flatten.length := by
        rw [List.length_flatten]
      _ = faces.length := hfinalCount
      _ = 24 := hfacesLength

  have hcompatible :
      ∀ trail ∈ coverTrails,
        CompatibleTrail (trail.map fullRow) := by
    intro rowTrail hrowTrail
    rcases List.mem_map.mp hrowTrail with
      ⟨arcTrail, harcTrail, rfl⟩
    have hArcChain := hfinalCompat arcTrail harcTrail
    have hArcNodup : arcTrail.Nodup :=
      (List.nodup_flatten.mp htrailsFlattenNodup).1
        arcTrail harcTrail
    simp only [List.map_map]
    constructor
    · rw [List.isChain_map]
      apply hArcChain.imp_of_mem_imp
      intro arc₁ arc₂ harc₁ harc₂ hcompat
      have harc₁Final : arc₁ ∈ finalArcs := by
        apply hfinalPerm.mem_iff.mp
        simp only [List.mem_flatten]
        exact ⟨arcTrail, harcTrail, harc₁⟩
      have harc₂Final : arc₂ ∈ finalArcs := by
        apply hfinalPerm.mem_iff.mp
        simp only [List.mem_flatten]
        exact ⟨arcTrail, harcTrail, harc₂⟩
      exact hfinalArcRowsCompatible
        harc₁Final harc₂Final hcompat
    · rw [List.pairwise_map]
      apply hArcNodup.imp_of_mem
      intro arc₁ arc₂ harc₁ harc₂ hne
      have harc₁Final : arc₁ ∈ finalArcs := by
        apply hfinalPerm.mem_iff.mp
        simp only [List.mem_flatten]
        exact ⟨arcTrail, harcTrail, harc₁⟩
      have harc₂Final : arc₂ ∈ finalArcs := by
        apply hfinalPerm.mem_iff.mp
        simp only [List.mem_flatten]
        exact ⟨arcTrail, harcTrail, harc₂⟩
      exact hfinalArcRowsDisjoint
        harc₁Final harc₂Final hne

  exact ⟨
    { trails := coverTrails
      rowCount := hrowCount
      trailCount := by simpa [coverTrails] using htrailCount
      compatible := hcompatible }⟩

/-- The `m = 0` registry slice is closed. -/
theorem no_realized_m0_candidate :
    ¬ ∃ (route : List Perm6) (hroute : IsHamiltonianRoute route)
      (c : RegistryCandidate),
      RouteRealizesRegistryCandidate route hroute c ∧
        c.family.m.val = 0 :=
  no_realized_m0_candidate_of_bridge m0CoverBridge

end Superperm6.Section57Closure
