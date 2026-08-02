import Verso
import VersoManual
import VersoBlueprint
import Superperm6.Path

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "2. Words and Hamiltonian paths" =>

:::group "path_model"
The exact overlap-graph formulation connecting arbitrary words to routes
through all 720 permutations.
:::

:::definition "overlap_cost" (parent := "path_model") (lean := "Superperm6.d")
For two permutation words, `d p q` is the least number of symbols that must be
appended after `p` so that the resulting word ends in `q`.  It is built from
the six-letter representation {uses "perm_word"}[].
:::

:::theorem "overlap_triangle" (parent := "path_model") (lean := "Superperm6.d_triangle")
The directed overlap cost satisfies the triangle inequality.
:::

:::proof "overlap_triangle"
The generic list-level overlap construction proves the inequality before it is
specialized to six-symbol permutation words.
:::

:::definition "hamiltonian_route" (parent := "path_model") (lean := "Superperm6.IsHamiltonianRoute")
A Hamiltonian route is a duplicate-free list containing every permutation in
{uses "perm6"}[].  Consequently it orders all 720 vertices exactly once.
:::

:::theorem "route_to_word" (parent := "path_model") (lean := "Superperm6.word_of_hamiltonian_route")
Every {uses "hamiltonian_route"}[] produces a
{uses "superpermutation"}[] whose length is six plus the route weight.
:::

:::proof "route_to_word"
Successive permutation words are joined with optimal overlaps.  Each route
vertex remains a contiguous factor of the resulting word.
:::

:::theorem "word_to_route" (parent := "path_model") (lean := "Superperm6.route_of_superpermutation")
Every arbitrary {uses "superpermutation"}[] yields a
{uses "hamiltonian_route"}[] of weight at most the word length minus six.
:::

:::proof "word_to_route"
Choose one occurrence of each permutation, prove the chosen starts injective,
sort them by position, and telescope the consecutive start gaps.  This permits
repeated factors and unused prefixes or suffixes.
:::

:::theorem "exact_path_formulation" (parent := "path_model") (lean := "Superperm6.exact_path_formulation")
For every budget, a {uses "superpermutation"}[] of length at most six plus the
budget exists if and only if a {uses "hamiltonian_route"}[] of weight at most
that budget exists.
:::

:::proof "exact_path_formulation"
The forward implication is {uses "word_to_route"}[] and the reverse
implication is {uses "route_to_word"}[].  Its axiom audit contains only
`propext`, `Classical.choice`, and `Quot.sound`.
:::
