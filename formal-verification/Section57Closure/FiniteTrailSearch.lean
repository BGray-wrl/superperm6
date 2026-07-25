import Section57Closure.ResetPhase

/-!
# Declarative finite row-trail enumeration

This file defines a small, transparent finite enumerator for prescribed row
length words.  It also proves completeness: every compatible trail whose
first oriented start is `1` occurs in the computed finset.  Consequently an
empty computed finset is a theorem about the mathematical row model, not a
claim about an opaque search procedure.

The first application closes the two-reset phase obstruction used by the
reset-capacity search: no compatible trail has length word
`555 r 555 s 555`, for reset lengths `r,s ∈ {1,2,3}`.
-/

namespace Superperm6.Section57Closure

open Superperm6

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

local instance : Inhabited Row := ⟨fullRow 1⟩

/-- Append every row of the requested length which preserves the complete
trail predicate. -/
def extendTrails (paths : Finset (List Row)) (lengthCode : Fin 5) :
    Finset (List Row) :=
  paths.biUnion fun path =>
    ((Finset.univ : Finset Row).filter fun row =>
      row.lengthCode = lengthCode ∧ CompatibleTrail (path ++ [row])).image
        fun row => path ++ [row]

def extendTrailWord : Finset (List Row) → List (Fin 5) → Finset (List Row)
  | paths, [] => paths
  | paths, code :: rest => extendTrailWord (extendTrails paths code) rest

/-- Exact trails with a prescribed nonempty length word, normalized so the
first oriented row start is the identity permutation. -/
def normalizedTrails : List (Fin 5) → Finset (List Row)
  | [] => {[]}
  | code :: rest =>
      extendTrailWord { [rowOfLength 1 code] } rest

private theorem compatibleTrail_prefix {xs ys : List Row}
    (h : CompatibleTrail (xs ++ ys)) : CompatibleTrail xs := by
  have hpref : xs <+: xs ++ ys := ⟨ys, rfl⟩
  exact ⟨h.1.prefix hpref, h.2.sublist hpref.sublist⟩

theorem mem_extendTrails {paths : Finset (List Row)} {path : List Row}
    {row : Row} {code : Fin 5}
    (hpath : path ∈ paths) (hcode : row.lengthCode = code)
    (hcompat : CompatibleTrail (path ++ [row])) :
    path ++ [row] ∈ extendTrails paths code := by
  simp only [extendTrails, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨path, hpath, row, ⟨hcode, hcompat⟩, rfl⟩

/-- Completeness of repeated extension from an arbitrary certified prefix. -/
theorem extendTrailWord_complete
    (paths : Finset (List Row)) (pre suffix : List Row)
    (codes : List (Fin 5))
    (hpre : pre ∈ paths)
    (hcodes : suffix.map Row.lengthCode = codes)
    (hcompat : CompatibleTrail (pre ++ suffix)) :
    pre ++ suffix ∈ extendTrailWord paths codes := by
  induction suffix generalizing paths pre codes with
  | nil =>
      simp only [List.map_nil] at hcodes
      subst codes
      simpa [extendTrailWord] using hpre
  | cons row rest ih =>
      cases codes with
      | nil => simp at hcodes
      | cons code more =>
          simp only [List.map_cons, List.cons.injEq] at hcodes
          rcases hcodes with ⟨hcode, hmore⟩
          let pre' := pre ++ [row]
          have hpre' : pre' ∈ extendTrails paths code := by
            apply mem_extendTrails hpre hcode
            apply compatibleTrail_prefix
              (xs := pre') (ys := rest)
            simpa [pre', List.append_assoc] using hcompat
          have hcompat' : CompatibleTrail (pre' ++ rest) := by
            simpa [pre', List.append_assoc] using hcompat
          simpa [extendTrailWord, pre', List.append_assoc] using
            ih (extendTrails paths code) pre' more hpre' hmore hcompat'

/-- Every normalized compatible trail with the given length word is present
in `normalizedTrails`. -/
theorem normalizedTrails_complete
    (rows : List Row) (codes : List (Fin 5))
    (hcodes : rows.map Row.lengthCode = codes)
    (hcompat : CompatibleTrail rows)
    (hfirst : rows ≠ [] → rows.head!.start = 1) :
    rows ∈ normalizedTrails codes := by
  cases rows with
  | nil =>
      simp only [List.map_nil] at hcodes
      subst codes
      simp [normalizedTrails]
  | cons row rest =>
      cases codes with
      | nil => simp at hcodes
      | cons code more =>
          simp only [List.map_cons, List.cons.injEq] at hcodes
          rcases hcodes with ⟨hcode, hmore⟩
          have hstart : row.start = 1 := by
            simpa using hfirst (by simp)
          have hrow : row = rowOfLength 1 code := by
            cases row
            simp_all [rowOfLength]
          subst row
          apply extendTrailWord_complete
            { [rowOfLength 1 code] } [rowOfLength 1 code] rest more
          · simp
          · exact hmore
          · simpa using hcompat

def resetCode (l : Fin 3) : Fin 5 := ⟨l.val, by omega⟩

def twoResetNineWord (left right : Fin 3) : List (Fin 5) :=
  [4, 4, 4, resetCode left, 4, 4, 4, resetCode right, 4, 4, 4]

/-- All normalized candidates for the only pattern not excluded by P2 when
two resets and nine full rows are present. -/
def twoResetNineTrails : Finset (List Row) :=
  (Finset.univ : Finset (Fin 3)).biUnion fun left =>
    (Finset.univ : Finset (Fin 3)).biUnion fun right =>
      normalizedTrails (twoResetNineWord left right)

/-- Fully checked finite obstruction behind the two-reset phase bound. -/
theorem twoResetNineTrails_empty : twoResetNineTrails = ∅ := by
  native_decide

theorem no_normalized_twoResetNineTrail (left right : Fin 3)
    (rows : List Row)
    (hcodes : rows.map Row.lengthCode = twoResetNineWord left right)
    (hcompat : CompatibleTrail rows)
    (hfirst : rows.head!.start = 1) : False := by
  have hmem : rows ∈ normalizedTrails (twoResetNineWord left right) :=
    normalizedTrails_complete rows _ hcodes hcompat (fun _ => hfirst)
  have hall : rows ∈ twoResetNineTrails := by
    simp only [twoResetNineTrails, Finset.mem_biUnion, Finset.mem_univ]
    exact ⟨left, trivial, right, trivial, hmem⟩
  rw [twoResetNineTrails_empty] at hall
  simp at hall

/-- Route-independent form of the two-reset phase obstruction, with arbitrary
oriented starts. -/
theorem no_three_full_reset_three_full_reset_three_full
    (p₀ p₁ p₂ r₀ p₃ p₄ p₅ r₁ p₆ p₇ p₈ : Perm6)
    (left right : Fin 3)
    (htrail : CompatibleTrail
      [ fullRow p₀, fullRow p₁, fullRow p₂, resetRow r₀ left,
        fullRow p₃, fullRow p₄, fullRow p₅, resetRow r₁ right,
        fullRow p₆, fullRow p₇, fullRow p₈ ]) : False := by
  let rows : List Row :=
    [ fullRow p₀, fullRow p₁, fullRow p₂, resetRow r₀ left,
      fullRow p₃, fullRow p₄, fullRow p₅, resetRow r₁ right,
      fullRow p₆, fullRow p₇, fullRow p₈ ]
  let normalized := rows.map (relabelRow p₀.symm)
  have hnormalized : CompatibleTrail normalized :=
    (compatibleTrail_map_relabel_iff p₀.symm rows).mpr htrail
  have hcodes : normalized.map Row.lengthCode = twoResetNineWord left right := by
    simp [normalized, rows, twoResetNineWord, resetCode, resetRow,
      relabelRow, fullRow, rowOfLength]
  have hfirst : normalized.head!.start = 1 := by
    change (fullRow (relabelPerm p₀.symm p₀)).start = 1
    rw [relabelPerm_self_symm]
    rfl
  exact no_normalized_twoResetNineTrail left right normalized
    hcodes hnormalized hfirst

end Superperm6.Section57Closure
