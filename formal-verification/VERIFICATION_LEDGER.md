# Verification ledger

This ledger audits `paper/superperm6.tex` against the Lean development.
Earlier revisions used “closed” for independence from the project's sole
admitted declaration; that boundary was eliminated on 2026-07-23 (section 2).  Results proved with `native_decide` additionally trust Lean's native evaluator
and code generator; `AxiomAudit.lean` exposes those theorem-specific axioms.

## 1. Fully verified claims

### Exact model and normalization

- All basic six-symbol permutation, overlap, rotation, and insertion facts
  used by the proof are represented directly.
- `exact_path_formulation` proves both directions of Lemma 2.1.  Its reverse
  direction chooses one occurrence of each factor, proves the chosen starts
  distinct, sorts them, and telescopes overlap costs.  It makes no
  uniqueness-of-occurrence assumption.
- `exists_normalized_route` proves Lemma 2.2 including endpoint exchanges.
  Each exchange preserves the Hamilton vertex set, does not increase weight,
  strictly raises the cost-one count, and terminates.
- Every Hamilton route of weight at most 865 yields the exact cheap-cover
  counts used in the manuscript, including `r+q+p≤29`, without an abstract
  counting premise.

### Orbit inequality and frontier

- Every rotation class meets the actual run-start set.
- Lean constructs the touched-block quotient graph from the route and proves
  `M-k≤r`, `k≤q`, `|S|≤5M`, and hence the orbit inequality.
- The route-specific proof that every quotient component contains a chain
  start is well-founded on route position.
- The frontier lift arithmetic, the 115 low-loss profiles, the 55 frontier
  profiles, and all associated bounds are exhaustive finite checks.

### Complete Section 4 permutation map

- `runStartPerm` is the actual first-return map of `R` on selected starts,
  not a postulated permutation.  Lean proves it has exactly 120 cycles.
- `TouchedState`, the restriction of `F`, the extension of `A` fixing holes,
  and `T=F*A` are explicitly constructed.
- Lean proves `|U|=5M`, `c(F)=M`, and `c(A)=120+|U\S|`.
- The incidence components of the concrete pair `(F,A)` are proved equal to
  the connected components of the route quotient graph.
- The generic permutation-map Euler formula is fully proved.  The proof uses
  permutation signs for parity and finite-dimensional real linear algebra
  for the face inequality; it does not rely on the manuscript's informal
  ribbon-orientation phrase “reverse one color if necessary.”
- Every `T`-cycle is proved to meet a selected start.  If that start is an
  actual cheap-edge destination, its `T`-predecessor is shown to occur
  strictly earlier in the route.  Well-founded descent therefore proves that
  every `T`-cycle contains a genuine cost-one/two chain start.  Consequently
  `c(T)≤q` is closed.
- For every normalized Hamilton route of weight at most 865, Lean derives
  `m+a+b+η=4`, the genus/fragmentation equation, and an exact valid
  `RegistryCandidate` with all displayed parameters identified.
- The 21 structural families and 152 family/`r` cases (151 after the stated
  generated-case convention) are reconstructed exhaustively.

### Verified Section 5 core

- Every finite consecutive run of holes on a `T`-orbit stays in one
  insertion block.
- For every state and every gap length zero through four, the complementary
  row has the claimed length, block, last state, entry triple, and exit
  triple.
- Selected starts in distinct quotient components have distinct blocks and
  disjoint rotation classes.
- The load-bearing existence statement in safe cyclic surgery is proved
  abstractly: among cyclic adjacent intervals, some pair lies on different
  trails or occurs in forward order on a common trail.
- There are exactly 3,600 rows; the endpoint table, length-four loop fact,
  full-block successor `G`, `G^4=id`, and the no-five-full-rows rule are
  verified.
- The additive `Section57Closure` library proves pruning rule P2 in both
  orientations by a verified simultaneous-symbol-relabeling reduction.
- Its prescribed-length row-trail enumerator is proved complete, and Lean
  verifies the two-reset obstruction `555 r 555 s 555` for all nine reset
  length pairs.
- In the hole-free (`m=0`) route slice, Lean proves `r=a=0`, `M=k=24`,
  `q=24+b`, `p+b=5`, no touched holes, `A=id`, `T=F`, and exact disjoint
  coverage of all rotation classes by the touched full-block masks.  It also
  proves that a 24-row cover by at most five compatible full-row trails is
  impossible.  The construction of that cover from the route is now proved
  (`m0CoverBridge`, Section57Closure/M0Bridge.lean).

### Upper bound and table arithmetic

- The canonical witness has length 872, contains all 720 permutations, and
  has exactly 720 distinct permutation windows.
- The printed family counts, `B` values, four-trail convolutions, strict
  numerical comparisons, coarsened count identities, and corrected forest
  payload arithmetic follow from their transcribed finite data.
- These last arithmetic statements do not establish that the external
  programs exhaust the mathematical row spaces.

## 2. Closure of the former boundary (2026-07-23)

The single admitted declaration recorded in earlier revisions of this
ledger has been **eliminated**.  `no_realized_registry_candidate` is now
proved (Superperm6/LowerBoundBoundary.lean) from two pillars via
`no_realized_registry_candidate_of_split_boundary`:

- `Section57Closure.m0CoverBridge` (Section57Closure/M0Bridge.lean):
  the hole-free surgery bridge, built on the abstract safe-cyclic-surgery
  theorem (Superperm6/Surgery.lean: `surgery_final`, `trail_deletion`),
  permutation cycle lists (Superperm6/CycleLists.lean), and the
  route-side chain materialization (Superperm6/Chains.lean,
  Superperm6/ChainTrails.lean).
- `Section57Closure.positiveMElimination`
  (Section57Closure/PositiveM.lean): the positive-`m` elimination.  Its
  bridge half is `coarsen_bridge_cases`
  (Superperm6/CoarsenBridge.lean, with CoarsenAux/CoarsenAccounting):
  every realized positive-`m` candidate yields a marked
  `CoarsenedInstance`, a budget-`u−1` instance, or an exact-charge
  `ForestInstance` with a genuine-block payload cover
  (Superperm6/Coarsen.lean).  Its finite half is the proved-complete
  mirror search layer (Section57Closure/SearchCoreData.lean,
  SearchCore.lean — completeness chain `no_trail_of_mirror_empty` /
  `no_trail_of_fast_mirror_empty` / `no_trail_of_phase_mirror_empty`
  with relabelling normalization) together with the certified capacity
  tables (Capacity.lean, CapacityChecks.lean: all 61 `c(X,H)` entries,
  `trail_rows_le_B`, 85 `Φ` caps, two-mark caps, phase-7.4), the sharp
  forest slices (SharpSlices.lean: m=2 r=0..2 template joins and
  two-block payload over the 16 covers; m=3 r=0..7 pair analysis with
  survivors only at r=4 and r=7, payload-refuted; m=4 skeleton
  `5553553552552553553555`, loop-insertion emptiness, six-block payload
  emptiness), and the per-family eliminations
  (Section57Closure/Eliminations.lean) joined over all 152 registry
  cases.

Consequently `no_normalized_hamiltonian_route_of_weight_at_most_865`,
`no_hamiltonian_route_of_weight_at_most_865`, the lower bound, and
`main_theorem` are now in the fully verified partition.  The axiom audit
(`lake -q lean AxiomAudit.lean`, exit 0) reports **no `sorryAx`**
anywhere; `main_theorem` depends only on `propext`, `Classical.choice`,
`Quot.sound`, and theorem-specific `native_decide` evaluation axioms for
finite computations.  A project-wide grep confirms zero `sorry` terms and
zero `axiom` declarations.  The former item-by-item absorption list
(global Section 5 accounting; route-to-model correspondence; search
exhaustiveness; the 152-case join) is discharged by, respectively, the
Surgery/Chains/Coarsen* chain, `coarsen_bridge_cases` plus the encode
lemmas of SearchCore, the enumeration-completeness theorems, and
PositiveM.  Every sharp-search count was checked against the 2026-07-22
independent Python audit and matched exactly (no numeric discrepancies).

Remaining trust base beyond the Lean kernel: the `native_decide`
evaluator/compiler for the finite computations, as accepted by the
project's existing policy (AxiomAudit.lean exposes the per-theorem
axioms).  The external Python/JSON replay suite is no longer part of the
trust base for the theorem.

## 3. False, underspecified, or corrected claims

No counterexample was found to the theorem or to any manuscript claim after
adding its intended hypotheses.  The audit found these qualifications.

1. **Natural subtraction guards (corrected).**  The displayed definitions of
   `a` and `m` cannot be manipulated over `Nat` without rank and size guards.
   The route-specific Lean derivation proves the needed inequalities before
   every subtraction step.

2. **Normalization endpoints (corrected).**  The manuscript's sentence that
   endpoint cases are “no weaker” omits the explicit weight and cost-one
   comparisons.  Lean proves those cases directly.

3. **Euler orientation (underspecified in prose, bypassed).**  The ribbon
   paragraph does not fix enough conventions to justify that its boundary
   cycles are `PQ` cycles.  Lean replaces that paragraph with a convention-
   independent algebraic proof of the exact numerical formula.

4. **Nonempty distinguished row (hidden assumption, corrected in arithmetic
   lemma).**  A distinguished row with `5-H` visible classes requires
   `H≤4`; `H=5` would produce an empty “row.”  `forest_payload_count` states
   `H≤4` explicitly.

5. **Frontier terminology (wording correction).**  The frontier lift may
   delete cost-three edges.  Calling all new breaks “cost-four connectors” is
   false terminology, although the capped-cover arithmetic itself is valid.

6. **Global Section 5 bridge (resolved in Lean; compressed in prose).**  An
   earlier audit found that the manuscript did not define one object carrying
   selected intervals, gap labels, trail positions, discarded faces,
   represented omissions, and off-block payload simultaneously.  The Lean
   development now carries these invariants through the
   `Surgery`/`Chains`/`Coarsen*` chain and closes the route-to-model bridge in
   `coarsen_bridge_cases`.  The qualification now concerns exposition in the
   manuscript, not a remaining formal boundary.

7. **Reset and marked capacities (resolved by trusted native evaluation).**
   P2, the complete two-reset obstruction, the searches with three through
   five resets, marked-row thresholds, and the sharp template/payload
   exclusions are connected to the declarative search spaces by completeness
   theorems in `SearchCore`, `Capacity`, `SharpSlices`, and `Eliminations`.
   Their finite conclusions retain the explicitly documented
   `native_decide` evaluator/compiler trust boundary.

8. **External proof-certificate gap (no longer part of the theorem's trust
   base).**  The Python replay's shared interval-building definitions and
   compact JSON certificates are not independently checkable proof objects.
   The final theorem does not rely on them: the corresponding searches and
   completeness links are present in Lean.  The remaining non-kernel trust is
   the theorem-specific `native_decide` evaluation axioms described above.

The direct unsymmetry-reduced Lean formulation of pruning rule P2 was
deliberately abandoned after a bounded compile attempt.  The replacement in
`Section57Closure/ResetPhase.lean` formalizes simultaneous symbol relabeling,
reduces to one normalized full-row start, and proves the finite residual
claim.  No result relies on the abandoned brute-force branch.

The frozen 14-stage manuscript replay was independently rerun from this
workspace on 2026-07-22.  All stages passed, ending with
`SUPERPERM6_SOLUTION_VERIFY_OK checks 14`; the locally frozen witness has
SHA-256 `a4196968add89027c9bcafe1d0330985de47acf41f623891ffade4fa4d1a9b34`
(including its final newline).
