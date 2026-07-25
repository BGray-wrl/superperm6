import Section57Closure.BoundaryReduction
import Section57Closure.Eliminations

/-!
# Elimination of every positive-hole registry candidate

The route-side coarsening trichotomy is combined with the three certified
registry-wide contradictions from `Eliminations.lean`.  Thus every realized
candidate with positive `m` is impossible.
-/

namespace Superperm6.Section57Closure

open Superperm6

/-- All realized positive-`m` registry candidates are eliminated. -/
theorem positiveMElimination : PositiveMElimination := by
  rintro ⟨route, hroute, c, hrealized, hm⟩
  have hc : c.valid := hrealized.1
  rcases coarsen_bridge_cases hrealized with
    hmarked | hoffBlock | hforest
  · obtain ⟨inst, hruns⟩ := hmarked
    exact no_marked_bridge_instance hc hm
      (by
        simpa [candidateK, candidateTau, candidateU] using inst)
      hruns
  · obtain ⟨hb, ⟨inst⟩⟩ := hoffBlock
    exact no_offBlock_bridge_instance hc hm hb
      (by
        simpa [candidateK, candidateTau, candidateU] using inst)
  · obtain ⟨inst⟩ := hforest
    exact no_forest_bridge_instance hc hm
      (by
        simpa [candidateK, candidateTau, candidateU] using inst)

end Superperm6.Section57Closure
