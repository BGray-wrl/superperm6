# Adversarial correctness audit of `superperm6-v2.tex`

Date: 2026-07-24

## Major red flags

### 1. The central bridge proposition states the wrong case split

**Severity: major; the proposition is not the theorem proved in Lean.**

The paper's Proposition “Bridge” says that, when \(b>0\), the resulting
certificate either has a represented omitted run or has total charge at most
\(u-1\) (`superperm6-v2.tex`, lines 645–679, especially 651–652).

That omits a third possibility: all hidden gaps can be artificial. In that
case there need be no represented omission and no off-block hole, so the
charge can remain exactly \(u\). What is obtained is an unmarked, exact-charge
forest certificate with its payload blocks. The paper itself relies on this
possibility later, saying that an artificial gap “returns the
already-excluded forest family” (lines 841–842 and 850).

The trusted Lean statement is explicitly a **three-way** alternative:

1. a coarsened instance with at least one represented omission run;
2. an off-block instance with charge budget \(u-1\); or
3. an exact-charge `ForestInstance` with \(r-a\) payload blocks.

See `formal-verification/Superperm6/CoarsenBridge.lean`, lines 426–453.
`formal-verification/Section57Closure/PositiveM.lean`, lines 20–34, separately
eliminates all three branches.

As written, Proposition 5.3 is false or at least materially too strong, and
the later appeal to artificial gaps is not justified by its statement.
Replace its last clause by the Lean three-way trichotomy. The forest branch
must be available for arbitrary \(b\), not only when \(b=0\).

### 2. The complementary-row lemma claims disjointness for the wrong class masks

**Severity: major proof defect in the cover-to-certificate bridge.**

The paper attaches to an unmarked row the cyclic classes of all positions in
the row (lines 538–540), then claims that rows from different quotient
components have disjoint sets of cyclic classes
(Lemma “Complementary rows” (iv), lines 579–580). Its proof says that states
in one cyclic class are joined by \(A\) (lines 592–595).

That argument applies only to selected run-start states. It does not apply to
concealed holes: the extension of \(A\) fixes holes. A complementary row can
contain such holes from other hidden gaps; those are exactly the positions
which are subsequently marked as omitted. Thus the unqualified raw-row
class-mask assertion is not established by the stated argument and is
stronger than what the certificate needs.

Lean proves the corrected statement:

- every **visible** position of a marked row is selected
  (`CoarsenAux.lean`, lines 295–308);
- a visible class has a selected witness in the row's quotient component
  (lines 310–346); and
- marked rows from distinct components have distinct blocks and disjoint
  **visible** masks (lines 357–401).

The paper's bridge proof invokes Lemma (iv) to obtain condition (C2)
(line 661), but (C2) itself correctly mentions visible classes. The repair is
to define the marked/visible mask before this lemma and state (iv) only for
visible, non-omitted positions. The proof must use selected witnesses, as Lean
does.

### 3. The genus-lemma proof omits its load-bearing inequality

**Severity: major write-up gap; the theorem is true and Lean proves it.**

Parity shows only that the deficit in

\[
c(P)+c(Q)+c(PQ)=|E|+2k-2g
\]

is even. To prove \(g\ge 0\), one still needs

\[
c(P)+c(Q)+c(PQ)\le |E|+2k.
\]

The bipartite incidence graph count in lines 433–438 directly gives only
\(c(P)+c(Q)\le |E|+k\). The paper then says that the desired conclusion is
“exactly” nonnegative genus of an associated bipartite map and cites a
reference, without defining the map or fixing the convention that makes its
faces the \(PQ\)-cycles. The following remark (lines 443–449) says that the
argument “above” instead uses finite-dimensional linear algebra, but no such
linear-algebra argument appears above.

Lean supplies the missing result by a substantial fixed-space argument:
`permutation_fixed_space_inequality` and `permutationMap_face_bound` in
`formal-verification/Superperm6/Euler.lean`, culminating at lines 778–803.

This can be repaired either by including that face inequality and a proof, or
by citing an exact permutation-map Euler theorem and specifying the product
and face conventions. The current paragraph does not do what the subsequent
remark says it does.

## Other correctness issues

### 4. The normalization proof still mishandles endpoint deletion

The exchange is valid, but the prose does not cover all of its cases. If
\(u=R x\) is currently the first or last vertex, deleting it removes one
incident edge rather than “bridging its two former neighbours.” Conversely,
the fact that the bad edge \(x\to R^2x\) is the final edge does **not** imply
that \(u\) is at an old endpoint, contrary to the last sentence of the proof
(lines 280–285).

Lean handles endpoint and interior deletion uniformly in
`routeWeight_erase_le` and `costOneCount_le_erase`
(`formal-verification/Superperm6/Normalization.lean`, lines 71–133), then
performs the insertion in `improve_decomposable_edge` (lines 224–274).
The paper needs a short case split on the old position of \(u\); its present
“final-edge case” is not the missing case.

### 5. The description of `native_decide` as kernel certificate checking is inaccurate

Lines 168–171 and 982–987 call the finite results “kernel-checked” and say
that the kernel checks the resulting certificate. A fresh axiom audit instead
shows that these theorems depend on generated constants named
`...native_decide.ax_...`. The kernel checks the surrounding proof term and
its use of those axioms; it does not replay the native computation as a
kernel reduction or check an independently produced proof certificate.

The paper later partly acknowledges the “per-theorem evaluation axiom,” and
its stated trust in the native evaluator/compiler is a coherent trust model.
The wording should therefore be: the development contains no `sorry` or
hand-written axioms, while finite propositions are accepted through
`native_decide`'s trusted evaluation axioms. This issue does not invalidate
the mathematical result under that declared trust model.

### 6. One capacity list is indexed incorrectly

Lines 859–862 give nine one-mark capacity values

`12,13,16,17,19,20,22,23,25`

but label them as values for \(u=0,\ldots,9\), which has ten inputs. The
zero-hole marked case is impossible; the full manuscript's earlier version
displayed a dash for \(u=0\). The v2 text should say \(u=1,\ldots,9\), or
restore the impossible entry.

### 7. The capacity-table claim needs a range qualifier

Appendix B says that entries outside the listed range have no feasible reset
lengths (lines 1068–1091). This is only true in the audited range
\(H\le 20\). For example, six reset weights can arithmetically sum to \(21\).
The proof never needs \(H>20\), so adding “within \(H\le20\)” fixes the issue.

### 8. The exact-length version of the path lemma omits a padding step

Lemma 2.1 is phrased as existence of a word of length exactly \(L\), while the
forward construction in its proof produces a word of length at most \(L\)
(lines 221–239). The statement is still true because one may append arbitrary
symbols to reach length \(L\), preserving every existing factor. Lean avoids
this small gap by stating the equivalence with a length inequality
(`formal-verification/Superperm6/Path.lean`, lines 208–221).

### 9. The provenance wording overidentifies the printed witness

Line 177 says the appendix reproduces “Houston's length-872 word.” The
repository's own `paper/ancillary/houston_872_provenance.md` says that the
canonical clean constructor emits a bytewise different witness from the
retrieved Houston string. This has no effect on the upper bound, but the
paper should call it a reconstructed length-872 witness, or explain the
equivalence under which it is being called Houston's word.

## Checks that did align with Lean

- A fresh `lake build` of `formal-verification` completed successfully
  (8,518 jobs).
- `lake env lean AxiomAudit.lean` reports no `sorryAx` in
  `main_theorem`; its dependencies are the standard logical axioms listed in
  the paper plus generated native-evaluation axioms.
- A source search found no `sorry` term or hand-written `axiom` declaration
  in the Lean files.
- The exact word printed in Appendix A matches
  `formal-verification/data/superperm6_872_clean.txt` after removing line
  breaks. Both have length 872 and stripped SHA-256
  `3ae234b6820a8734d1d2f342d7599b535292c344f553fd0ef8ab07448044979c`.
- The word/route equivalence, normalization theorem, cheap-cover identities,
  orbit inequality, 115/55 profile counts, 21 families, 152 registry cases,
  witness scan, capacity tables, bridge trichotomy, and final elimination all
  have corresponding current Lean theorems.

I did not rerun or reconstruct the independent Python empirical pipeline; the
comparison above treats the current Lean development as the trusted base, as
requested.

## Overall verdict

The Lean development supports the headline theorem \(s(6)=872\), and the
paper agrees with it through the route-to-registry reduction and on the final
finite conclusion. However, v2 is not yet a correctness-complete write-up:
its central bridge proposition omits a case that Lean and the later
elimination require, its row-disjointness lemma uses raw rather than visible
classes, and its genus proof does not contain the inequality it claims to
provide.

The first two defects should be fixed by transcribing the exact Lean
three-way bridge and marked-visible disjointness statements. The genus
paragraph should then be replaced by the actual face-bound lemma or an exact,
convention-complete citation. The remaining issues are local corrections and
do not threaten the main theorem.
