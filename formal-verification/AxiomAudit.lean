import Superperm6

/-!
# Representative axiom audit

Run this file separately from `lake build`.  Every declaration printed below
is free of `sorryAx`, including `no_realized_registry_candidate` and
`main_theorem`; the former boundary was closed on 2026-07-23.  Finite
computations visibly depend on the theorem-specific trusted axiom generated
by `native_decide`; apart from those, the only axioms are `propext`,
`Classical.choice`, and `Quot.sound`.
-/

#print axioms Superperm6.exact_path_formulation
#print axioms Superperm6.witness_parses
#print axioms Superperm6.witness_isSuperpermutation
#print axioms Superperm6.admissible_profile_count
#print axioms Superperm6.validFamilies_eq_published
#print axioms Superperm6.full_block_successor
#print axioms Superperm6.no_five_pairwise_disjoint_full_rows
#print axioms Superperm6.B_reconstructed_from_cTable
#print axioms Superperm6.lower_bound_iff_no_light_route

#print axioms Superperm6.exists_normalized_route
#print axioms Superperm6.routeStructuralCounts_of_weight_at_most_865
#print axioms Superperm6.permutationMapEulerFormula
#print axioms Superperm6.touchedTPerm_cycleCount_le_chainStartSet_card
#print axioms Superperm6.normalized_light_route_realizes_registryCandidate
#print axioms Superperm6.hole_run_stays_in_one_block
#print axioms Superperm6.exists_safe_cyclic_pair

#print axioms Superperm6.no_realized_registry_candidate
#print axioms Superperm6.no_normalized_hamiltonian_route_of_weight_at_most_865
#print axioms Superperm6.no_hamiltonian_route_of_weight_at_most_865
#print axioms Superperm6.lower_bound_from_boundary
#print axioms Superperm6.main_theorem
