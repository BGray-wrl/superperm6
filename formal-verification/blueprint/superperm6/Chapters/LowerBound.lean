import Verso
import VersoManual
import VersoBlueprint
import Superperm6.Main

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "4. The lower bound and final theorem" =>

:::group "lower_bound"
The reduction from a hypothetical short route to the finite Section 5--7
contradiction.
:::

:::theorem "route_normalization" (parent := "lower_bound")
Every Hamiltonian route can be normalized without increasing its weight.  The
compiled declaration is `Superperm6.exists_normalized_route`.
:::

:::proof "route_normalization"
Repeatedly improve a decomposable edge.  The measure consisting of route
length minus the number of cost-one edges strictly decreases, so the process
terminates at a normalized route without increasing weight.
:::

```lean "route_normalization"
namespace Superperm6.Blueprint

theorem route_normalization {route : List Perm6}
    (hroute : IsHamiltonianRoute route) :
    ∃ route' : List Perm6,
      IsHamiltonianRoute route' ∧ IsNormalizedRoute route' ∧
      routeWeight route' ≤ routeWeight route :=
  exists_normalized_route hroute

end Superperm6.Blueprint
```

:::theorem "route_to_registry" (parent := "lower_bound")
Every normalized Hamiltonian route of weight at most 865 realizes one of the
exact registry candidates.  The compiled declaration is
`Superperm6.normalized_light_route_realizes_registryCandidate`.
:::

:::proof "route_to_registry"
The proof passes through cheap-cover extraction, the orbit inequality,
frontier arithmetic, the route permutation map, and the Euler/registry
reduction.
:::

```lean "route_to_registry"
namespace Superperm6.Blueprint

theorem route_to_registry {route : List Perm6}
    (hroute : IsHamiltonianRoute route)
    (hnormal : IsNormalizedRoute route)
    (hweight : routeWeight route ≤ 865) :
    ∃ c : RegistryCandidate,
      RouteRealizesRegistryCandidate route hroute c :=
  normalized_light_route_realizes_registryCandidate
    hroute hnormal hweight

end Superperm6.Blueprint
```

:::theorem "m0_cover_bridge" (parent := "lower_bound")
Every realized registry candidate with no holes yields the full-trail cover
required by the hole-free finite contradiction.  The compiled declaration is
`Superperm6.Section57Closure.m0CoverBridge`.
:::

:::proof "m0_cover_bridge"
When the hole count is zero, the gap complement on every chain is the full row
on the next face.  The proof organizes the face permutation into disjoint
cycles and converts the route's chain trails into the exact cover required by
the finite `M0Certificate` contradiction.
:::

```lean "m0_cover_bridge"
namespace Superperm6.Blueprint

theorem m0_cover_bridge : Section57Closure.M0CoverBridge :=
  Section57Closure.m0CoverBridge

end Superperm6.Blueprint
```

:::theorem "positive_m_elimination" (parent := "lower_bound")
No realized registry candidate with a positive number of holes survives the
coarsening bridge and complete finite eliminations.  The compiled declaration
is `Superperm6.Section57Closure.positiveMElimination`.
:::

:::proof "positive_m_elimination"
The coarsening bridge gives three exhaustive cases: a marked instance, an
off-block instance, or a forest instance.  The corresponding certified finite
elimination refutes each case after the candidate parameters are rewritten.
:::

```lean "positive_m_elimination"
namespace Superperm6.Blueprint

theorem positive_m_elimination :
    Section57Closure.PositiveMElimination :=
  Section57Closure.positiveMElimination

end Superperm6.Blueprint
```

:::theorem "registry_exclusion" (parent := "lower_bound") (lean := "Superperm6.no_realized_registry_candidate")
No registry candidate can be realized by an actual Hamiltonian route.
:::

:::proof "registry_exclusion"
Split on whether the hole count is zero.  The zero case uses
{uses "m0_cover_bridge"}[]; the positive case uses
{uses "positive_m_elimination"}[].
:::

:::theorem "no_light_route" (parent := "lower_bound") (lean := "Superperm6.no_hamiltonian_route_of_weight_at_most_865")
There is no Hamiltonian route of weight at most 865.
:::

:::proof "no_light_route"
Normalize a hypothetical route with {uses "route_normalization"}[], map it to
a registry candidate using {uses "route_to_registry"}[], and contradict
{uses "registry_exclusion"}[].
:::

:::theorem "lower_bound_872" (parent := "lower_bound") (lean := "Superperm6.lower_bound_from_boundary")
Every {uses "superpermutation"}[] has length at least 872.
:::

:::proof "lower_bound_872"
A word of length at most 871 would yield, by
{uses "exact_path_formulation"}[], a Hamiltonian route of weight at most 865,
contradicting {uses "no_light_route"}[].
:::

:::theorem "main_theorem" (parent := "lower_bound") (lean := "Superperm6.main_theorem")
The minimum length of a superpermutation on six symbols is exactly 872; in
Lean, this is {uses "minimum_length"}[] specialized to 872.
:::

:::proof "main_theorem"
The exact witness {uses "verified_upper_bound"}[] proves the upper bound, and
{uses "lower_bound_872"}[] proves the matching universal lower bound.
:::
