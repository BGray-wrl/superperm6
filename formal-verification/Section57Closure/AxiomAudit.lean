import Section57Closure

/-!
# Axiom audit for the additive Section 5--7 verification layer

The finite exclusions use `native_decide` and therefore expose Lean's local
native-evaluation axiom.  None of these declarations may contain `sorryAx`.
-/

#print axioms Superperm6.Section57Closure.no_four_fulls_then_reset_normalized
#print axioms Superperm6.Section57Closure.no_reset_then_four_fulls_normalized
#print axioms Superperm6.Section57Closure.no_four_fulls_then_reset
#print axioms Superperm6.Section57Closure.no_reset_then_four_fulls

#print axioms Superperm6.Section57Closure.normalizedTrails_complete
#print axioms Superperm6.Section57Closure.twoResetNineTrails_empty
#print axioms Superperm6.Section57Closure.no_three_full_reset_three_full_reset_three_full

#print axioms Superperm6.Section57Closure.m0_runStartPerm_eq_one
#print axioms Superperm6.Section57Closure.m0_p_add_b_eq_five
#print axioms Superperm6.Section57Closure.m0_all_touched_selected
#print axioms Superperm6.Section57Closure.m0_touchedAPerm_eq_one
#print axioms Superperm6.Section57Closure.m0_touchedTPerm_eq_touchedFPerm
#print axioms Superperm6.Section57Closure.touchedFullClassCover_eq_allRClasses
#print axioms Superperm6.Section57Closure.m0_distinct_touchedBlocks_disjoint_fullClassMasks

#print axioms Superperm6.Section57Closure.full_row_trail_length_le_four
#print axioms Superperm6.Section57Closure.no_m0FullTrailCover
#print axioms Superperm6.Section57Closure.no_realized_m0_candidate_of_bridge
#print axioms Superperm6.Section57Closure.no_realized_registry_candidate_of_split_boundary
