import Verso
import VersoManual
import VersoBlueprint
import Superperm6.Basic

open Verso.Genre
open Verso.Genre.Manual
open Informal

#doc (Manual) "1. The statement" =>

:::group "word_model"
The exact six-symbol alphabet, permutation words, occurrence relation, and
minimum-length proposition used by the theorem.
:::

:::definition "symbol6" (parent := "word_model") (lean := "Superperm6.Symbol6")
`Symbol6` is the six-element alphabet `Fin 6`.  Its zero-based representation
is in bijection with the paper's symbols one through six.
:::

:::definition "perm6" (parent := "word_model") (lean := "Superperm6.Perm6")
`Perm6` is the type of bijections of {uses "symbol6"}[] with itself.  It has
exactly 720 elements.
:::

:::definition "word" (parent := "word_model") (lean := "Superperm6.Word")
A `Word` is an arbitrary finite list over {uses "symbol6"}[].  Its length is
deliberately not fixed: word length is the quantity minimized by the theorem.
:::

:::definition "perm_word" (parent := "word_model") (lean := "Superperm6.permWord")
`permWord` lists the six values of a {uses "perm6"}[] in position order and
therefore produces an element of {uses "word"}[].
:::

:::theorem "perm_word_contract" (parent := "word_model") (lean := "Superperm6.permWord_injective")
Permutation words have length six, have no repeated symbols, and distinct
permutations have distinct words.
:::

:::proof "perm_word_contract"
The three compiled declarations are `permWord_length`, `permWord_nodup`, and
`permWord_injective`.  The attached Lean preview points to injectivity; the
other two contracts are used throughout the development.
:::

:::definition "occurs" (parent := "word_model") (lean := "Superperm6.Occurs")
A permutation occurs in a word when its {uses "perm_word"}[] is a contiguous
factor of that word.
:::

:::definition "superpermutation" (parent := "word_model") (lean := "Superperm6.IsSuperpermutation")
A word is a superpermutation when every {uses "perm6"}[] satisfies
{uses "occurs"}[].  Repeated factors and unused prefixes or suffixes are
allowed, exactly as in the standard definition.
:::

:::definition "minimum_length" (parent := "word_model") (lean := "Superperm6.IsMinimumLength")
`IsMinimumLength n` requires both a {uses "superpermutation"}[] of length
exactly `n` and a proof that every superpermutation has length at least `n`.
Thus `IsMinimumLength 872` is the formal statement that `s(6) = 872`.
:::
