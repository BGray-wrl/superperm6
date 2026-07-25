import Superperm6.Normalization

/-!
# Extracting the cheap-cover parameters from a route

This file formalizes the route-counting part of equations (2.3)--(2.5).
In particular, the bound of 600 cost-one edges is proved from the 120
rotation classes; it is not supplied as a numerical hypothesis.
-/

namespace Superperm6

/-- Number of cost-two edges in a route. -/
def costTwoCount : List Perm6 → ℕ
  | p :: q :: rest => (if d p q = 2 then 1 else 0) + costTwoCount (q :: rest)
  | _ => 0

/-- Number of cost-three edges in a route. -/
def costThreeCount : List Perm6 → ℕ
  | p :: q :: rest => (if d p q = 3 then 1 else 0) + costThreeCount (q :: rest)
  | _ => 0

/-- Number of edges of cost at least four in a route. -/
def highCostCount : List Perm6 → ℕ
  | p :: q :: rest => (if 4 ≤ d p q then 1 else 0) + highCostCount (q :: rest)
  | _ => 0

/-- The route weight after replacing every edge cost above four by four. -/
def cappedRouteWeight : List Perm6 → ℕ
  | p :: q :: rest => min (d p q) 4 + cappedRouteWeight (q :: rest)
  | _ => 0

/-- The sources of the cost-one edges, in route order. -/
def costOneSources : List Perm6 → List Perm6
  | p :: q :: rest =>
      if d p q = 1 then p :: costOneSources (q :: rest)
      else costOneSources (q :: rest)
  | _ => []

/-- Destinations of the selected cost-one edges. -/
def costOneDestinations : List Perm6 → List Perm6
  | p :: q :: rest =>
      if d p q = 1 then q :: costOneDestinations (q :: rest)
      else costOneDestinations (q :: rest)
  | _ => []

/-- Destinations of all selected edges of cost at most two. -/
def cheapTwoDestinations : List Perm6 → List Perm6
  | p :: q :: rest =>
      if d p q ≤ 2 then q :: cheapTwoDestinations (q :: rest)
      else cheapTwoDestinations (q :: rest)
  | _ => []

@[simp] theorem costOneSources_length (route : List Perm6) :
    (costOneSources route).length = costOneCount route := by
  induction route with
  | nil => simp [costOneSources, costOneCount]
  | cons p tail ih =>
      cases tail with
      | nil => simp [costOneSources, costOneCount]
      | cons q rest =>
          simp only [costOneSources, costOneCount]
          split <;> simp_all <;> omega

theorem costOneSources_sublist (route : List Perm6) :
    List.Sublist (costOneSources route) route := by
  induction route with
  | nil => simp [costOneSources]
  | cons p tail ih =>
      cases tail with
      | nil => simp [costOneSources]
      | cons q rest =>
          simp only [costOneSources]
          split
          · exact ih.cons₂ p
          · exact ih.cons p

theorem costOneSources_nodup {route : List Perm6} (h : route.Nodup) :
    (costOneSources route).Nodup :=
  (costOneSources_sublist route).nodup h

@[simp] theorem costOneDestinations_length (route : List Perm6) :
    (costOneDestinations route).length = costOneCount route := by
  induction route with
  | nil => simp [costOneDestinations, costOneCount]
  | cons p tail ih =>
      cases tail with
      | nil => simp [costOneDestinations, costOneCount]
      | cons q rest =>
          simp only [costOneDestinations, costOneCount]
          split <;> simp_all <;> omega

theorem costOneDestinations_sublist_tail (route : List Perm6) :
    List.Sublist (costOneDestinations route) route.tail := by
  induction route with
  | nil => simp [costOneDestinations]
  | cons p tail ih =>
      cases tail with
      | nil => simp [costOneDestinations]
      | cons q rest =>
          simp only [costOneDestinations]
          split
          · exact ih.cons_cons q
          · exact ih.cons q

theorem costOneDestinations_sublist (route : List Perm6) :
    List.Sublist (costOneDestinations route) route :=
  (costOneDestinations_sublist_tail route).trans (List.tail_sublist route)

theorem costOneDestinations_nodup {route : List Perm6} (h : route.Nodup) :
    (costOneDestinations route).Nodup :=
  (costOneDestinations_sublist route).nodup h

theorem cheapTwoDestinations_sublist_tail (route : List Perm6) :
    List.Sublist (cheapTwoDestinations route) route.tail := by
  induction route with
  | nil => simp [cheapTwoDestinations]
  | cons p tail ih =>
      cases tail with
      | nil => simp [cheapTwoDestinations]
      | cons q rest =>
          simp only [cheapTwoDestinations]
          split
          · exact ih.cons_cons q
          · exact ih.cons q

theorem cheapTwoDestinations_sublist (route : List Perm6) :
    List.Sublist (cheapTwoDestinations route) route :=
  (cheapTwoDestinations_sublist_tail route).trans (List.tail_sublist route)

theorem cheapTwoDestinations_nodup {route : List Perm6} (h : route.Nodup) :
    (cheapTwoDestinations route).Nodup :=
  (cheapTwoDestinations_sublist route).nodup h

theorem cheapTwoDestinations_length {route : List Perm6}
    (hnodup : route.Nodup) :
    (cheapTwoDestinations route).length =
      costOneCount route + costTwoCount route := by
  induction route with
  | nil => simp [cheapTwoDestinations, costOneCount, costTwoCount]
  | cons p tail ih =>
      cases tail with
      | nil => simp [cheapTwoDestinations, costOneCount, costTwoCount]
      | cons q rest =>
          have hpq : p ≠ q := by
            intro hpq
            subst q
            simp at hnodup
          have hpos := d_pos_of_ne hpq
          have hi := ih hnodup.tail
          simp only [cheapTwoDestinations, costOneCount, costTwoCount]
          by_cases hle : d p q ≤ 2 <;>
            by_cases h1 : d p q = 1 <;>
            by_cases h2 : d p q = 2 <;>
            simp [hle, h1, h2, hi] <;> omega

theorem mem_costOneDestinations_gives_edge {route : List Perm6} {u : Perm6}
    (hu : u ∈ costOneDestinations route) :
    ∃ p : Perm6, [p, u] <:+: route ∧ d p u = 1 := by
  induction route with
  | nil => simp [costOneDestinations] at hu
  | cons p tail ih =>
      cases tail with
      | nil => simp [costOneDestinations] at hu
      | cons q rest =>
          simp only [costOneDestinations] at hu
          by_cases hpq : d p q = 1
          · rw [if_pos hpq] at hu
            rcases List.mem_cons.mp hu with hqu | hu
            · subst u
              exact ⟨p, List.infix_append_left, hpq⟩
            · obtain ⟨a, ha, hd⟩ := ih hu
              exact ⟨a, List.infix_cons ha, hd⟩
          · rw [if_neg hpq] at hu
            obtain ⟨a, ha, hd⟩ := ih hu
            exact ⟨a, List.infix_cons ha, hd⟩

theorem mem_cheapTwoDestinations_gives_edge {route : List Perm6} {u : Perm6}
    (hu : u ∈ cheapTwoDestinations route) :
    ∃ p : Perm6, [p, u] <:+: route ∧ d p u ≤ 2 := by
  induction route with
  | nil => simp [cheapTwoDestinations] at hu
  | cons p tail ih =>
      cases tail with
      | nil => simp [cheapTwoDestinations] at hu
      | cons q rest =>
          simp only [cheapTwoDestinations] at hu
          by_cases hpq : d p q ≤ 2
          · rw [if_pos hpq] at hu
            rcases List.mem_cons.mp hu with hqu | hu
            · subst u
              exact ⟨p, List.infix_append_left, hpq⟩
            · obtain ⟨a, ha, hd⟩ := ih hu
              exact ⟨a, List.infix_cons ha, hd⟩
          · rw [if_neg hpq] at hu
            obtain ⟨a, ha, hd⟩ := ih hu
            exact ⟨a, List.infix_cons ha, hd⟩

private theorem mem_costOneDestinations_cons (a : Perm6)
    {route : List Perm6} {q : Perm6}
    (hq : q ∈ costOneDestinations route) :
    q ∈ costOneDestinations (a :: route) := by
  cases route with
  | nil => simp [costOneDestinations] at hq
  | cons b rest =>
      cases rest with
      | nil => simp [costOneDestinations] at hq
      | cons c tail =>
          simp only [costOneDestinations]
          split
          · exact List.mem_cons_of_mem _ hq
          · exact hq

private theorem mem_costOneDestinations_append_pair (pre post : List Perm6)
    (p q : Perm6) (hcost : d p q = 1) :
    q ∈ costOneDestinations (pre ++ p :: q :: post) := by
  induction pre with
  | nil => simp [costOneDestinations, hcost]
  | cons a pre ih =>
      simpa only [List.cons_append] using mem_costOneDestinations_cons a ih

theorem pair_infix_mem_costOneDestinations {route : List Perm6} {p q : Perm6}
    (hpair : [p, q] <:+: route) (hcost : d p q = 1) :
    q ∈ costOneDestinations route := by
  rcases hpair with ⟨pre, post, hroute⟩
  rw [← hroute]
  simpa [List.append_assoc] using
    mem_costOneDestinations_append_pair pre post p q hcost

private theorem mem_cheapTwoDestinations_cons (a : Perm6)
    {route : List Perm6} {q : Perm6}
    (hq : q ∈ cheapTwoDestinations route) :
    q ∈ cheapTwoDestinations (a :: route) := by
  cases route with
  | nil => simp [cheapTwoDestinations] at hq
  | cons b rest =>
      cases rest with
      | nil => simp [cheapTwoDestinations] at hq
      | cons c tail =>
          simp only [cheapTwoDestinations]
          split
          · exact List.mem_cons_of_mem _ hq
          · exact hq

private theorem mem_cheapTwoDestinations_append_pair (pre post : List Perm6)
    (p q : Perm6) (hcost : d p q ≤ 2) :
    q ∈ cheapTwoDestinations (pre ++ p :: q :: post) := by
  induction pre with
  | nil => simp [cheapTwoDestinations, hcost]
  | cons a pre ih =>
      simpa only [List.cons_append] using mem_cheapTwoDestinations_cons a ih

theorem pair_infix_mem_cheapTwoDestinations {route : List Perm6} {p q : Perm6}
    (hpair : [p, q] <:+: route) (hcost : d p q ≤ 2) :
    q ∈ cheapTwoDestinations route := by
  rcases hpair with ⟨pre, post, hroute⟩
  rw [← hroute]
  simpa [List.append_assoc] using
    mem_cheapTwoDestinations_append_pair pre post p q hcost

/-- Starts of the maximal cost-one runs, represented as the vertices which
are not destinations of a selected cost-one edge. -/
def runStartSet (route : List Perm6) : Finset Perm6 :=
  Finset.univ \ (costOneDestinations route).toFinset

/-- Starts of the maximal chains using costs one and two. -/
def chainStartSet (route : List Perm6) : Finset Perm6 :=
  Finset.univ \ (cheapTwoDestinations route).toFinset

theorem runStartSet_card {route : List Perm6}
    (hroute : IsHamiltonianRoute route) :
    (runStartSet route).card = 720 - costOneCount route := by
  rw [runStartSet, Finset.card_sdiff]
  simp only [Finset.inter_univ, Finset.card_univ, card_perm6]
  rw [List.toFinset_card_of_nodup (costOneDestinations_nodup hroute.1)]
  have hlen := costOneDestinations_length route
  omega

theorem chainStartSet_card {route : List Perm6}
    (hroute : IsHamiltonianRoute route) :
    (chainStartSet route).card =
      720 - (costOneCount route + costTwoCount route) := by
  rw [chainStartSet, Finset.card_sdiff]
  simp only [Finset.inter_univ, Finset.card_univ, card_perm6]
  rw [List.toFinset_card_of_nodup (cheapTwoDestinations_nodup hroute.1)]
  have hlen := cheapTwoDestinations_length hroute.1
  omega

theorem mem_costOneSources_gives_edge {route : List Perm6} {u : Perm6}
    (hu : u ∈ costOneSources route) : [u, R u] <:+: route := by
  induction route with
  | nil => simp [costOneSources] at hu
  | cons p tail ih =>
      cases tail with
      | nil => simp [costOneSources] at hu
      | cons q rest =>
          simp only [costOneSources] at hu
          by_cases hpq : d p q = 1
          · rw [if_pos hpq] at hu
            rcases List.mem_cons.mp hu with hpu | hu
            · subst u
              have hq : q = R p := (cost_one_successor p q).mp hpq
              subst q
              exact List.infix_append_left
            · exact List.infix_cons (ih hu)
          · rw [if_neg hpq] at hu
            exact List.infix_cons (ih hu)

theorem hamiltonian_route_length {route : List Perm6}
    (hroute : IsHamiltonianRoute route) : route.length = 720 := by
  have huniv : route.toFinset = (Finset.univ : Finset Perm6) := by
    ext p
    simp [hroute.2 p]
  calc
    route.length = route.toFinset.card :=
      (List.toFinset_card_of_nodup hroute.1).symm
    _ = (Finset.univ : Finset Perm6).card := by rw [huniv]
    _ = 720 := by simp [card_perm6]

/-- Every route edge has exactly one of the four capped costs. -/
theorem route_edge_count_partition {route : List Perm6}
    (hnodup : route.Nodup) :
    costOneCount route + costTwoCount route + costThreeCount route +
        highCostCount route = route.length - 1 := by
  induction route with
  | nil => simp [costOneCount, costTwoCount, costThreeCount, highCostCount]
  | cons p tail ih =>
      cases tail with
      | nil => simp [costOneCount, costTwoCount, costThreeCount, highCostCount]
      | cons q rest =>
          have hpq : p ≠ q := by
            intro hpq
            subst q
            simp at hnodup
          have hpos := d_pos_of_ne hpq
          have htail : (q :: rest).Nodup := hnodup.tail
          have hi := ih htail
          have hi' :
              costOneCount (q :: rest) + costTwoCount (q :: rest) +
                  costThreeCount (q :: rest) + highCostCount (q :: rest) =
                rest.length := by
            simpa using hi
          simp only [costOneCount, costTwoCount, costThreeCount, highCostCount,
            List.length_cons]
          by_cases h1 : d p q = 1 <;>
            by_cases h2 : d p q = 2 <;>
            by_cases h3 : d p q = 3 <;>
            by_cases h4 : 4 ≤ d p q <;>
            simp [h1, h2, h3, h4, hi'] <;> omega

theorem cappedRouteWeight_le (route : List Perm6) :
    cappedRouteWeight route ≤ routeWeight route := by
  induction route with
  | nil => simp [cappedRouteWeight, routeWeight]
  | cons p tail ih =>
      cases tail with
      | nil => simp [cappedRouteWeight, routeWeight]
      | cons q rest =>
          simp only [cappedRouteWeight, routeWeight]
          have hmin : min (d p q) 4 ≤ d p q := min_le_left _ _
          omega

/-- Capped weight expressed by its edge counts. -/
theorem cappedRouteWeight_eq_counts {route : List Perm6}
    (hnodup : route.Nodup) :
    cappedRouteWeight route =
      costOneCount route + 2 * costTwoCount route +
        3 * costThreeCount route + 4 * highCostCount route := by
  induction route with
  | nil => simp [cappedRouteWeight, costOneCount, costTwoCount,
      costThreeCount, highCostCount]
  | cons p tail ih =>
      cases tail with
      | nil => simp [cappedRouteWeight, costOneCount, costTwoCount,
          costThreeCount, highCostCount]
      | cons q rest =>
          have hpq : p ≠ q := by
            intro hpq
            subst q
            simp at hnodup
          have hpos := d_pos_of_ne hpq
          have hi := ih hnodup.tail
          simp only [cappedRouteWeight, costOneCount, costTwoCount,
            costThreeCount, highCostCount]
          by_cases h1 : d p q = 1 <;>
            by_cases h2 : d p q = 2 <;>
            by_cases h3 : d p q = 3 <;>
            by_cases h4 : 4 ≤ d p q <;>
            simp [h1, h2, h3, h4, hi] <;> omega

/-- In a normalized route, every retained cost-two edge is the
nondecomposable successor `N₂`. -/
theorem normalized_cost_two_successor {route : List Perm6}
    (hnormal : IsNormalizedRoute route) :
    route.IsChain fun p q => d p q = 2 → q = N₂ p := by
  exact hnormal.imp fun {p q} hnot hcost =>
    (cost_two_successors p q).mp hcost |>.resolve_left hnot

/-! ## The 120 missed rotation edges -/

/-- Rotation classes really form a partition: membership determines the
class.  This is a small finite fact about the explicit rotation map. -/
theorem rClass_eq_of_mem : ∀ p q : Perm6,
    q ∈ rClass p → rClass q = rClass p := by
  native_decide

theorem R_mem_rClass_of_mem : ∀ p q : Perm6,
    q ∈ rClass p → R q ∈ rClass p := by
  native_decide

abbrev RotationClass := ↥allRClasses

private theorem rotationClass_nonempty (C : RotationClass) : C.1.Nonempty := by
  rcases Finset.mem_image.mp C.2 with ⟨p, _hp, hC⟩
  rw [← hC]
  apply Finset.card_pos.mp
  rw [rClass_card]
  omega

/-- The member of a rotation class occurring last in a Hamilton route. -/
noncomputable def lastInRotationClass (route : List Perm6)
    (C : RotationClass) : Perm6 :=
  Classical.choose (Finset.exists_max_image C.1 (fun p => route.idxOf p)
    (rotationClass_nonempty C))

theorem lastInRotationClass_mem (route : List Perm6)
    (C : RotationClass) : lastInRotationClass route C ∈ C.1 :=
  (Classical.choose_spec (Finset.exists_max_image C.1 (fun p => route.idxOf p)
    (rotationClass_nonempty C))).1

theorem idxOf_le_lastInRotationClass (route : List Perm6)
    (C : RotationClass) {p : Perm6} (hp : p ∈ C.1) :
    route.idxOf p ≤ route.idxOf (lastInRotationClass route C) :=
  (Classical.choose_spec (Finset.exists_max_image C.1 (fun p => route.idxOf p)
    (rotationClass_nonempty C))).2 p hp

theorem idxOf_succ_of_pair_infix {route : List Perm6} {x y : Perm6}
    (hnodup : route.Nodup) (hx : x ∈ route) (hy : y ∈ route)
    (hxy : [x, y] <:+: route) :
    route.idxOf y = route.idxOf x + 1 := by
  rw [List.infix_iff_getElem?] at hxy
  obtain ⟨i, hi, hpair⟩ := hxy
  have hix := hpair 0 (by simp)
  have hiy := hpair 1 (by simp)
  simp at hix hiy
  obtain ⟨hibound, hix'⟩ := List.getElem?_eq_some_iff.mp hix
  obtain ⟨hisbound, hiy'⟩ := List.getElem?_eq_some_iff.mp hiy
  have hxbound : route.idxOf x < route.length :=
    List.idxOf_lt_length_iff.mpr hx
  have hybound : route.idxOf y < route.length :=
    List.idxOf_lt_length_iff.mpr hy
  have hxget := List.getElem_idxOf hxbound
  have hyget := List.getElem_idxOf hybound
  have hxi : route.idxOf x = i :=
    hnodup.getElem_inj_iff.mp (hxget.trans hix'.symm)
  have hyi : route.idxOf y = i + 1 :=
    hnodup.getElem_inj_iff.mp (hyget.trans (by simpa [Nat.add_comm] using hiy'.symm))
  omega

theorem last_rotation_edge_absent {route : List Perm6}
    (hroute : IsHamiltonianRoute route) (C : RotationClass) :
    lastInRotationClass route C ∉ costOneSources route := by
  intro hsource
  let u := lastInRotationClass route C
  have huC : u ∈ C.1 := lastInRotationClass_mem route C
  have hRuC : R u ∈ C.1 := by
    rcases Finset.mem_image.mp C.2 with ⟨p, _hp, hpC⟩
    rw [← hpC] at huC ⊢
    exact R_mem_rClass_of_mem p u huC
  have hpair : [u, R u] <:+: route := mem_costOneSources_gives_edge hsource
  have hsucc := idxOf_succ_of_pair_infix hroute.1 (hroute.2 u)
    (hroute.2 (R u)) hpair
  have hmax := idxOf_le_lastInRotationClass route C hRuC
  dsimp [u] at hsucc hmax
  omega

private theorem lastInRotationClass_injective (route : List Perm6) :
    Function.Injective (lastInRotationClass route) := by
  intro C D hCD
  apply Subtype.ext
  have huC := lastInRotationClass_mem route C
  have huD := lastInRotationClass_mem route D
  rcases Finset.mem_image.mp C.2 with ⟨p, _hp, hpC⟩
  rcases Finset.mem_image.mp D.2 with ⟨q, _hq, hqD⟩
  have huCp : lastInRotationClass route C ∈ rClass p := by
    rwa [hpC]
  have huDq : lastInRotationClass route D ∈ rClass q := by
    rwa [hqD]
  have hclassC : rClass (lastInRotationClass route C) = C.1 :=
    (rClass_eq_of_mem p _ huCp).trans hpC
  have hclassD : rClass (lastInRotationClass route D) = D.1 :=
    (rClass_eq_of_mem q _ huDq).trans hqD
  calc
    C.1 = rClass (lastInRotationClass route C) := hclassC.symm
    _ = rClass (lastInRotationClass route D) := congrArg rClass hCD
    _ = D.1 := hclassD

/-- A Hamilton route uses at most five cost-one edges from each of the 120
directed rotation cycles, hence at most 600 in total. -/
theorem costOneCount_le_six_hundred {route : List Perm6}
    (hroute : IsHamiltonianRoute route) : costOneCount route ≤ 600 := by
  let missed : Finset Perm6 :=
    Finset.univ.image (lastInRotationClass route)
  let selected : Finset Perm6 := (costOneSources route).toFinset
  have hmissedCard : missed.card = 120 := by
    calc
      missed.card = (Finset.univ : Finset RotationClass).card := by
        exact Finset.card_image_of_injective _
          (lastInRotationClass_injective route)
      _ = Fintype.card RotationClass := Finset.card_univ
      _ = allRClasses.card := Fintype.card_coe allRClasses
      _ = 120 := number_of_rClasses
  have hselectedCard : selected.card = costOneCount route := by
    simpa [selected] using List.toFinset_card_of_nodup
      (costOneSources_nodup hroute.1)
  have hdisjoint : Disjoint selected missed := by
    rw [Finset.disjoint_left]
    intro u huSelected huMissed
    simp only [selected, List.mem_toFinset] at huSelected
    simp only [missed, Finset.mem_image, Finset.mem_univ, true_and] at huMissed
    obtain ⟨C, hCu⟩ := huMissed
    rw [← hCu] at huSelected
    exact last_rotation_edge_absent hroute C huSelected
  have hunion : selected ∪ missed ⊆ (Finset.univ : Finset Perm6) := by simp
  have hcard := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisjoint, hselectedCard, hmissedCard] at hcard
  simp [card_perm6] at hcard
  omega

/-! ## Exact cheap-cover parameters -/

/-- The numerical data extracted from deleting all route edges of cost at
least four and then successively regarding cost-one, cost-two, and
cost-three edges as joins. -/
structure CheapCoverProfile where
  r : ℕ
  q : ℕ
  p : ℕ
  deriving DecidableEq

def CheapCoverProfile.loss (x : CheapCoverProfile) : ℕ :=
  120 + x.r + x.q + x.p

def CheapCoverProfile.admissible (x : CheapCoverProfile) : Prop :=
  x.r ≤ 600 ∧ 1 ≤ x.p ∧ x.p ≤ x.q ∧ x.q ≤ 120 + x.r

/-- Equation (2.3), the capped-length identity (2.4), and all subtraction
side conditions, derived from an actual Hamilton route. -/
theorem cheap_cover_profile_of_hamiltonian_route {route : List Perm6}
    (hroute : IsHamiltonianRoute route) :
    ∃ x : CheapCoverProfile,
      x.admissible ∧
      costOneCount route = 600 - x.r ∧
      costTwoCount route = 120 + x.r - x.q ∧
      costThreeCount route = x.q - x.p ∧
      highCostCount route = x.p - 1 ∧
      6 + cappedRouteWeight route = 842 + x.r + x.q + x.p := by
  let x₁ := costOneCount route
  let x₂ := costTwoCount route
  let x₃ := costThreeCount route
  let x₄ := highCostCount route
  let r := 600 - x₁
  let p := x₄ + 1
  let q := x₃ + p
  let x : CheapCoverProfile := ⟨r, q, p⟩
  have hlen : route.length = 720 := hamiltonian_route_length hroute
  have hpart := route_edge_count_partition hroute.1
  have hx₁ : x₁ ≤ 600 := costOneCount_le_six_hundred hroute
  have hcount : x₁ + x₂ + x₃ + x₄ = 719 := by
    simpa [x₁, x₂, x₃, x₄, hlen] using hpart
  have hr : r ≤ 600 := by simp [r]
  have hp1 : 1 ≤ p := by simp [p]
  have hpq : p ≤ q := by simp [q]
  have hqr : q ≤ 120 + r := by
    dsimp [q, p, r, x₁, x₂, x₃, x₄] at *
    omega
  have hx1eq : x₁ = 600 - r := by
    dsimp [r]
    omega
  have hx2eq : x₂ = 120 + r - q := by
    dsimp [q, p, r] at *
    omega
  have hx3eq : x₃ = q - p := by
    simp [q]
  have hx4eq : x₄ = p - 1 := by
    simp [p]
  have hcap := cappedRouteWeight_eq_counts hroute.1
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hr, hp1, hpq, hqr⟩
  · simpa [x, x₁] using hx1eq
  · simpa [x, x₂] using hx2eq
  · simpa [x, x₃] using hx3eq
  · simpa [x, x₄] using hx4eq
  · dsimp [x]
    rw [hcap]
    dsimp [x₁, x₂, x₃, x₄] at hx1eq hx2eq hx3eq hx4eq ⊢
    omega

/-- A route of weight at most 865 yields a genuine admissible profile of
loss at most 149.  This is the formal route-to-arithmetic boundary used by
the later frontier argument. -/
theorem cheap_cover_profile_of_weight_at_most_865 {route : List Perm6}
    (hroute : IsHamiltonianRoute route) (hweight : routeWeight route ≤ 865) :
    ∃ x : CheapCoverProfile,
      x.admissible ∧ x.loss ≤ 149 ∧
      costOneCount route = 600 - x.r ∧
      costTwoCount route = 120 + x.r - x.q ∧
      costThreeCount route = x.q - x.p ∧
      highCostCount route = x.p - 1 ∧
      6 + cappedRouteWeight route = 842 + x.r + x.q + x.p := by
  obtain ⟨x, hadm, hx1, hx2, hx3, hx4, hcap⟩ :=
    cheap_cover_profile_of_hamiltonian_route hroute
  have hcapLe := cappedRouteWeight_le route
  have hloss : x.loss ≤ 149 := by
    have hcapLe' : 6 + cappedRouteWeight route ≤ 6 + routeWeight route :=
      Nat.add_le_add_left hcapLe 6
    rw [hcap] at hcapLe'
    dsimp [CheapCoverProfile.loss]
    omega
  exact ⟨x, hadm, hloss, hx1, hx2, hx3, hx4, hcap⟩

end Superperm6
