# Adversarial correctness audit of `superperm6-synopsis.tex`

Date: 2026-07-24

## Major red flags

### 1. The displayed definition of \(B(u)\) is missing a necessary constraint

**Severity: major; as written, the capacity values and the eliminations do not
follow from the definition.**

The synopsis defines

\[
B(u)=\max_{X,H}\{c(X,H)+X+u-H\}
\]

and immediately lists \(B(0)=4\) (`superperm6-synopsis.tex`, lines 287–295).
The maximization must be restricted to \(H\le u\). This is not cosmetic:
the certified table contains \(c(1,2)=6\), so the formula as printed gives

\[
B(0)\ge 6+1+0-2=5,
\]

contradicting the displayed value \(B(0)=4\).

The trusted Lean definition has the missing guard:
`BfromTable` uses an entry only `if H ≤ u`
(`formal-verification/Superperm6/Consequences.lean`, lines 31–42).
The model-level bound likewise assumes \(H\le v\)
(`formal-verification/Section57Closure/Capacity.lean`, lines 212–246).

The formula should be

\[
B(u)=\max_{\substack{(X,H)\text{ feasible}\\H\le u}}
       \{c(X,H)+X+u-H\},
\]

or, still more precisely, a maximum over entries of the certified
`cTable` satisfying \(H\le u\). Since the \(m=1\), genus-one, and later
capacity eliminations use the printed \(B\)-values, the written argument has
a real gap until this condition is restored.

### 2. The bridge proof idea skips the operation that actually produces \(k\) rows

**Severity: major gap in the synopsis's explanation of its central bridge;
the lemma statement itself agrees with Lean.**

The synopsis says that repeated surgery “collapses each cycle to one row,
leaving \(k\) rows—one per component” (lines 266–270). Those are two
different operations. Surgery contracts every \(\mathsf T\)-cycle and
therefore initially leaves

\[
c(\mathsf T)=k+a-2g
\]

contracted rows, by the synopsis's own equation on line 209. This need not
equal \(k\); for example, \(a=1,g=0\) gives \(k+1\) cycles.

Lean then performs the missing step: it chooses one contracted face in each
quotient component and deletes all other contracted face-arcs. The choice of
representatives and proof that exactly \(k\) are retained are in
`formal-verification/Superperm6/CoarsenBridge.lean`, lines 145–245; deletion
of the others and its contribution to the trail budget are at lines 209–309.
In particular, deleting \(c(\mathsf T)-k\) arcs can create trail breaks, so
this step is also part of the proof of the bound
\(\tau\le\eta+1+b\).

The proof sketch should explicitly say:

1. surgery contracts each \(\mathsf T\)-cycle;
2. one contracted cycle is retained per quotient component;
3. the other contracted cycles are deleted, with the resulting trail breaks
   charged in the \(\eta+1+b\) budget.

Without that step, the stated row count and trail bound do not follow from
the prose proof.

### 3. The \(\mathsf G\)-argument does not bound all full rows in a trail by four

**Severity: material false lemma; its use in the \(m=0\) case is valid only
because those trails contain no nonfull rows.**

The synopsis says that, because the “next full block” map has order four, “a
compatible class-disjoint trail holds \(\le4\) full rows” (lines 283–286).
This is false when nonfull rows separate the full rows. The
\(\mathsf G\)-successor rule applies to two **consecutive full rows**.
A reset or another nonfull row breaks that recurrence, after which a new
full segment can begin.

The trusted theorem
`Superperm6.no_five_pairwise_disjoint_full_rows` assumes compatibility
between each consecutive pair of the five displayed full rows
(`formal-verification/Superperm6/Rows.lean`, lines 112–132). It proves that
a consecutive all-full segment has length at most four, not that an arbitrary
trail contains at most four full rows in total.

There is also a certified counterexample inside the development:
\(c(1,2)=6\). By `cTable_entry`, that entry is realized by a compatible,
class-disjoint ordinary trail with one reset of weight two and six full rows
(`formal-verification/Superperm6/Consequences.lean`, lines 16–18, and
`formal-verification/Section57Closure/Capacity.lean`, lines 170–203).

The correct statement is: “Every maximal consecutive segment of full rows
has length at most four.” The \(m=0\) elimination remains valid because all
24 of its rows are full, so each of its trails is such a segment. The
\(c(X,H)\) search, rather than the bare \(\mathsf G\)-argument, handles trails
with resets.

### 4. The upper-bound window claim is false for the frozen witness

**Severity: material factual error, although it does not invalidate the upper
bound.**

The synopsis says that the length-872 witness “has exactly \(720\) distinct
length-six windows, all permutations” (lines 327–330), and repeats “\(720\)
distinct windows” in the finite-claims list (line 347).

The trusted witness facts say something different:

- there are \(867\) six-symbol windows;
- exactly \(720\) of them are permutation windows; and
- those \(720\) permutation windows are pairwise distinct.

See `formal-verification/Superperm6/Witness.lean`, lines 47–56. A direct scan
of the frozen witness also shows that all \(867\) windows are distinct:
\(720\) permutation windows and \(147\) non-permutation windows.

The correct sentence is: “The witness has 867 length-six windows; exactly
720 are permutations, and those 720 are pairwise distinct.” Only the fact
that all 720 permutations occur is needed for \(s(6)\le872\).

## Other correctness and auditability issues

### 5. The trust-model partition incorrectly calls the structural reduction kernel-only

Lines 364–366 distinguish the word-to-coarsening reduction as “checked by the
kernel outright” from the finite claims that rely on the compiler and native
evaluator. That separation is false. A fresh `AxiomAudit.lean` run shows, for
example:

- `exists_normalized_route` depends on native-evaluation axioms for the
  cost-one and cost-two successor classifications;
- `routeStructuralCounts_of_weight_at_most_865` depends on native-evaluation
  axioms for class/block and successor facts; and
- the route-to-registry and bridge boundary transitively depend on many such
  finite facts.

The overall trust model remains coherent: there is no `sorry` or hand-written
axiom, and `main_theorem` depends on the standard logical axioms plus
per-theorem `native_decide` evaluation axioms. But evaluator trust is used
throughout the reduction, not only in Section 8's large searches. The
synopsis should say that the deductive composition is kernel-checked while
some of its finite lemmas, both early and late, enter through
`native_decide`.

Relatedly, the claim that Section 8 itemizes *everything* computational is
not literal. Early finite lemmas such as `cost_one_successor`,
`cost_two_successors`, orbit/cardinality facts, and several endpoint-map
identities are also native-evaluated and are not in that list.

### 6. The claim-to-Lean map points the genus lemma at the wrong theorem

The map associates the three-cycle genus formula with
`Euler.two_cycle_counts_le_card_add_components` (line 402). That theorem
proves only

\[
c(P)+c(Q)\le |E|+k;
\]

it says nothing about \(c(PQ)\) and does not discharge Lemma 4.

The exact Lean theorem matching the synopsis's genus statement is
`Superperm6.permutationMapEulerFormula`, built from
`Superperm6.permutationMap_face_bound`; see
`formal-verification/Superperm6/Euler.lean`, lines 778–803. The genus lemma
itself is correct, but its promised exact audit pointer is not.

### 7. “All eliminations are capacity \(<k\)” is not true

Line 297 introduces every elimination as being of the form
“capacity \(<k\).” The sharp forest cases are different. In the surviving
equality cases, numerical capacity reaches \(k\); Lean then exhausts exact
trail systems and refutes the required payload:

- `m2_sharp_payload_counts`,
- `m3_sharp_payload_counts`, and
- `m4_sharp_payload_count`

in `formal-verification/Section57Closure/SharpSlices.lean`, lines 2648–2710.
The subsequent bullets partly reveal this, so the final logic is present,
but the blanket characterization is false. It should say that most cases
die by a strict capacity bound and the capacity-equality cases die by exact
template/payload searches.

### 8. “\(2\) trails” in the \(m=4\) bullet has the wrong mathematical meaning

The parenthetical “(\(2\) trails)” on line 311 is liable to be read as a
two-trail certificate. The \(m=4\) registry family has
\(\tau=\eta+1+b=1\), and Lean's sharp instance is
`ForestInstance (28-r) 1 (20-r) r`: it has at most one trail.

What equals two is the number of normalized realizations of that one-trail
length skeleton (`m4_sharp_base_count = 2` and `m4_skeleton_words` in
`SharpSlices.lean`, lines 2698–2706). Replace the parenthetical with
“realized by exactly two normalized one-trails.”

## Checks that align with Lean

- The synopsis repairs the full paper's most serious bridge-statement error:
  Lemma 5 gives all three Lean alternatives, including the independent
  exact-charge forest branch for arbitrary \(b\).
- It also correctly uses disjoint **visible** class masks rather than the
  unjustified raw row masks.
- The genus lemma is now a correct statement, and the text accurately
  identifies the fixed-space argument used by Lean to prove the face bound.
- The endpoint case in the normalization proof is acknowledged.
- The word/path reduction, cheap-cover accounting, orbit inequality,
  frontier lift, defect equation, 115/55 counts, 21 families, 152 cases,
  capacity values (once \(H\le u\) is restored), bridge trichotomy, and final
  Lean theorem all otherwise agree with the trusted formalization.
- A fresh `lake env lean AxiomAudit.lean` run reports no `sorryAx` dependency
  for `main_theorem`; it reports the standard logical axioms and generated
  native-evaluation axioms.

I did not inspect the broader repository or reconstruct the independent
empirical pipeline. The comparison treats the current Lean development as
the trusted base; the only direct data check was the small window-count
claim about the frozen 872-symbol witness.

## Overall verdict

The synopsis is substantially better and much closer to the Lean proof than
`superperm6-v2.tex`. Its bridge **statement**, visible-mask condition, and
genus statement are now correct, and I found no mismatch that undermines the
Lean theorem \(s(6)=872\).

It is not yet a correctness-clean synopsis, however. The printed \(B(u)\)
definition is mathematically false without \(H\le u\), the bridge proof sketch
omits the essential retain-one-face-per-component/deletion step, the
\(\mathsf G\) bound is stated for arbitrary trails when it applies only to
consecutive full segments, and the upper-bound window count is false. Those
four should be fixed before calling the note a complete logical skeleton. The
remaining issues concern faithful audit pointers and accurate descriptions
of which finite arguments and trust assumptions are actually used.
