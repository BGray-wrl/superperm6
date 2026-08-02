import Superperm6.Basic

/-!
# The explicit length-872 witness

The canonical witness is read at elaboration time from the frozen ancillary
file.  `include_str` expands its contents into the Lean declaration.  The
subsequent finite propositions are discharged with Lean's trusted native
evaluator; `AxiomAudit.lean` exposes that trust explicitly.
-/

namespace Superperm6

def witnessText : String :=
  include_str ".." / "data" / "superperm6_872_clean.txt"

def digit? : Char → Option Symbol6
  | '1' => some 0
  | '2' => some 1
  | '3' => some 2
  | '4' => some 3
  | '5' => some 4
  | '6' => some 5
  | _ => none

/-- Parse decimal digits one through six, represented internally by elements
of the six-element finite type.  One final newline is permitted because the
frozen file is POSIX text; every other non-digit makes parsing fail. -/
def parseWitnessText (text : String) : Option Word :=
  let chars := text.toList
  let chars := if chars.getLast? = some '\n' then chars.dropLast else chars
  chars.mapM digit?

/-- The checked witness.  The empty default makes a malformed embedded file
fail the length and coverage theorems below instead of silently dropping
unexpected characters. -/
def witness : Word := (parseWitnessText witnessText).getD []

theorem witness_parses : parseWitnessText witnessText = some witness := by
  native_decide

theorem witness_length : witness.length = 872 := by native_decide

set_option maxHeartbeats 0 in
theorem witness_isSuperpermutation : IsSuperpermutation witness := by
  native_decide

def windows (n : ℕ) (w : List α) : List (List α) :=
  (List.range (w.length + 1 - n)).map fun i => (w.drop i).take n

def IsPermutationWindow (w : Word) : Prop := w.length = 6 ∧ w.Nodup

instance (w : Word) : Decidable (IsPermutationWindow w) :=
  inferInstanceAs (Decidable (w.length = 6 ∧ w.Nodup))

def permutationWindows : List Word :=
  (windows 6 witness).filter IsPermutationWindow

/-- The witness has 867 six-symbol windows. -/
theorem witness_window_count : (windows 6 witness).length = 867 := by native_decide

/-- Exactly 720 windows are permutations. -/
theorem witness_permutation_window_count : permutationWindows.length = 720 := by
  native_decide

/-- Those 720 permutation windows are pairwise distinct. -/
theorem witness_permutation_windows_nodup : permutationWindows.Nodup := by
  native_decide

theorem verified_upper_bound :
    ∃ w : Word, IsSuperpermutation w ∧ w.length = 872 :=
  ⟨witness, witness_isSuperpermutation, witness_length⟩

end Superperm6
