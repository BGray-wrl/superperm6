# Spec: Superperm6/Surgery.lean — abstract safe cyclic surgery

Self-contained abstract module (no route imports; may import
Superperm6.Rows for `Triple` and Superperm6.Section5Core for
`exists_safe_cyclic_pair`, or reprove a list-level safe-pair lemma —
whichever is easier).

## Model

Work over an arbitrary `{α : Type*} [DecidableEq α]` of items (chains).

A *state* is:
- `faces : List (List α)` — fixed cyclic faces (nonempty, all items
  globally distinct = the flatten of faces is Nodup);
- `arcs : List (List α)` grouped per face: represent as
  `parts : List (List (List α))`, same length as `faces`, where
  `(parts[i]).flatten` is a rotation of `faces[i]` (List.IsRotated) and
  every arc is nonempty;
- `trails : List (List (List α))` — trails of arcs; the multiset of arcs
  appearing in `trails` equals the multiset of arcs in `parts`
  (formalize: `trails.flatten ~ parts.flatten` as List.Perm);
- endpoint maps `al be : List α → Triple` given by
  `al arc = A arc.head!`, `be arc = B arc.getLast!` for parameter
  functions `A B : α → Triple` (so al/be of a merged arc are forced);
- compatibility: `∀ t ∈ trails, t.IsChain (fun x y => B x.getLast! = A y.head!)`.

Initial state: `parts[i] = (faces[i]).map (fun a => [a])` (singleton arcs);
any `trails` satisfying the invariant (supplied by the caller).

## Required theorem

```
theorem surgery_final
    (A B : α → Triple) (faces : List (List α)) (trails₀ : …)
    (hyps : initial invariants) :
    ∃ trails' : List (List (List α)),
      (∀ t ∈ trails', t.IsChain (fun x y => B x.getLast! = A y.head!)) ∧
      trails'.length ≤ trails₀.length + (numItems − faces.length) ∧
      -- one arc per face, and that arc is a rotation of the face:
      trails'.flatten.length = faces.length ∧
      ∃ perm : trails'.flatten ~ finalArcs, ∀ i, finalArcs[i] ≠ [] ∧
        finalArcs[i].IsRotated faces[i]
```

State it in whatever equivalent packaging is most provable, but the
consumer needs exactly:
1. every face is represented by ONE final arc which is a *rotation* of
   the face list (so its head is a distinguished "cut" item and its last
   is the cyclic predecessor of the head);
2. final arcs sit on ≤ `trails₀.length + (Σ faces sizes − #faces)` trails
   with the endpoint-chain condition (via A of head / B of last);
3. nothing else about trails is needed.

Also provide the *deletion* lemma:

```
theorem trail_deletion (trails : List (List β)) (compat …) (dead : β → Prop) :
    ∃ trails', (chains preserved) ∧ items = original minus dead ∧
      trails'.length ≤ trails.length + (number of dead items)
```
(dropping an item from a trail splits it into ≤ 2 chains).

## Proof route (recommended)

Induct on `numArcs − numFaces` (total merges left).
- If every face has one arc: done (rotation invariant gives conclusion).
- Else pick a face with ≥ 2 arcs. Among its cyclically-adjacent arc pairs
  (consecutive in `parts[i]`, plus the wraparound pair (last, first)),
  at least one pair (x, y) with y the cyclic successor of x satisfies:
  x and y lie in different trails, or x occurs strictly before y in the
  same trail. Proof: pick the arc of that face whose (trail, position)
  is lexicographically/positionally minimal among the face's arcs — its
  cyclic PREDECESSOR pair works… simplest correct argument (used in
  Section5Core.exists_safe_cyclic_pair): take x = the arc of the face
  with minimal position in its trail among face arcs on that trail…
  Actually reuse the existing abstract lemma if convenient: items = arcs
  of that face, next = cyclic successor, trail/position from the trail
  lists, faithful by Nodup.
- Merge: z = x ++ y. parts[i]: replace …x,y… by …z… (or wraparound:
  [y,…,x] → [x++y? careful: wraparound pair (x=last, y=first):
  new parts[i] = [x ++ y] ++ middle? — must keep flatten a rotation:
  replacing last+first by a single arc means rotating the arc list so the
  pair is adjacent; rotations of parts[i] are allowed since flatten
  stays rotated].
- Trails: if x ∈ t₁ = P ++ [x] ++ S and y ∈ t₂ = Q ++ [y] ++ R with
  t₁ ≠ t₂ (different list positions in `trails`): new trails =
  (P ++ [z] ++ R) :: S :: Q :: rest (drop empties or keep them — empty
  trails are harmless chains; keeping them simplifies length bookkeeping:
  length + 1). If same trail P ++ [x] ++ W ++ [y] ++ R: new =
  (P ++ [z] ++ R) :: W :: rest (length + 1).
  Chain preservation: B z.getLast! = B y.getLast!, A z.head! = A x.head!,
  plus the old chain facts. (x before y needed in the same-trail case so
  the decomposition is P x W y R.)
- Multiset invariant: replace {x,y} by {z} on both sides.

## Quality bar

No `sorry`, no new axioms. `native_decide` unnecessary here (all
abstract). Keep the file self-contained and under ~600 lines if possible.
Use mathlib list lemmas (List.IsRotated, List.Perm, List.IsChain — note
`List.IsChain` in this project is `List.Chain'`-style: check
ResetPhase.lean usage `rows.IsChain RowCompatible`). Build with:
`PATH=$PWD/.elan/bin:$PATH lake build Superperm6.Surgery`.
