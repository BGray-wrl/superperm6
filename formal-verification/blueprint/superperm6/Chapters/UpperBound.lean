import Verso
import VersoManual
import VersoBlueprint
import Superperm6.Witness

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "3. The upper bound" =>

:::group "upper_bound"
The frozen length-872 witness and its finite coverage checks.
:::

:::definition "witness_parser" (parent := "upper_bound") (lean := "Superperm6.parseWitnessText")
The embedded text is parsed fail-closed: decimal digits one through six are
accepted, one final newline is permitted, and every other character rejects
the input.
:::

:::theorem "witness_parses" (parent := "upper_bound") (lean := "Superperm6.witness_parses")
The frozen ancillary file parses successfully through {uses "witness_parser"}[].
:::

:::proof "witness_parses"
Lean evaluates the parser on the embedded file with `native_decide`; malformed
or out-of-alphabet input would make the equality false.
:::

:::theorem "witness_length" (parent := "upper_bound") (lean := "Superperm6.witness_length")
The parsed witness has length exactly 872.
:::

:::proof "witness_length"
Lean computes the length of the successfully parsed embedded witness with
`native_decide`.
:::

:::theorem "witness_superpermutation" (parent := "upper_bound") (lean := "Superperm6.witness_isSuperpermutation")
Every one of the 720 six-symbol permutations occurs as a contiguous factor of
the witness, so it satisfies {uses "superpermutation"}[].
:::

:::proof "witness_superpermutation"
The decidable coverage proposition is evaluated with `native_decide`.  This
step therefore uses the documented native evaluator and code-generator trust
boundary.
:::

:::theorem "verified_upper_bound" (parent := "upper_bound") (lean := "Superperm6.verified_upper_bound")
There exists a {uses "superpermutation"}[] of length exactly 872.
:::

:::proof "verified_upper_bound"
Combine {uses "witness_length"}[] and
{uses "witness_superpermutation"}[].
:::
