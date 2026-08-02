import Verso
import VersoManual
import VersoBlueprint

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "5. Independent review" =>

:::author "alok_singh" (name := "Alok Singh")
:::

# Review statement

[Alok Singh](https://alok.github.io) has read and believes the Lean code to be
a correct formalization.

This is a human assessment of the correspondence between the mathematical
claim and the Lean development.  It is not an additional formal premise of
{bpref "main_theorem"}[].

:::group "review_record"
Scope and trust boundary of the independent formalization review.
:::

:::definition "review_scope" (parent := "review_record") (owner := "alok_singh")
The review followed the specification surface from the six-symbol word model,
through the exact path formulation and both bounds, to the final theorem.  It
also checked malformed-input behavior, the route-to-registry boundary, and the
Section 5--7 closure.
:::

:::definition "logical_trust" (parent := "review_record") (owner := "alok_singh")
Structural proofs expose only `propext`, `Classical.choice`, and `Quot.sound`
where those standard logical principles are used.  The development contains no
`sorry` and declares no hand-written axioms.
:::

:::definition "native_trust" (parent := "review_record") (owner := "alok_singh")
Finite propositions proved with `native_decide` additionally trust Lean's
native evaluator and code generator through theorem-specific evaluation
axioms.  The axiom-audit modules expose this boundary explicitly.
:::

:::definition "supplement_status" (parent := "review_record") (owner := "alok_singh")
The external Python supplement independently corroborates the finite counts
but is not a dependency or trust assumption of the Lean theorem.
:::
