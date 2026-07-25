import Superperm6.Registry

/-!
# Verified arithmetic consequences of the finite tables

This file records the published capacity data and verifies all straightforward
arithmetic extracted from it: the `B` table, convolutions, monotonicity, and
strict comparisons.  The entries are taken as data *here* so that this file
stays independent of the finite-search layer; they are not assumed globally.
Every one of the 61 `c(X,H)` entries is proved about the real `MarkedRow`
model in `Section57Closure.Capacity`, on top of the search-completeness
theorems of `Section57Closure.SearchCore`.
-/

namespace Superperm6

/-- Triples `(X,H,c(X,H))` printed in Appendix B. -/
def cTable : List (ℕ × ℕ × ℕ) :=
  [ (0,0,4),
    (1,2,6), (1,3,6), (1,4,6),
    (2,4,8), (2,5,8), (2,6,8), (2,7,8), (2,8,8),
    (3,6,8), (3,7,10), (3,8,10), (3,9,10), (3,10,10), (3,11,10), (3,12,10),
    (4,8,10), (4,9,11), (4,10,12), (4,11,12), (4,12,12), (4,13,12),
      (4,14,12), (4,15,12), (4,16,12),
    (5,10,10), (5,11,12), (5,12,14), (5,13,14), (5,14,14), (5,15,14),
      (5,16,14), (5,17,14), (5,18,14), (5,19,14), (5,20,13),
    (6,12,11), (6,13,13), (6,14,16), (6,15,16), (6,16,16), (6,17,16),
      (6,18,16), (6,19,15), (6,20,15),
    (7,14,12), (7,15,14), (7,16,15), (7,17,17), (7,18,17), (7,19,17), (7,20,17),
    (8,16,12), (8,17,15), (8,18,15), (8,19,16), (8,20,16),
    (9,18,13), (9,19,14), (9,20,15),
    (10,20,14) ]

/-- Formula (6.2), evaluated from the printed `c(X,H)` records. -/
def BfromTable (u : ℕ) : ℕ :=
  cTable.foldl (fun best row =>
    let (X, H, c) := row
    if H ≤ u then max best (c + X + u - H) else best) 0

def publishedB : List ℕ :=
  [4,5,7,8,10,11,12,13,14,15,16,17,19,20,22,23,24,25,26,27,28]

theorem B_reconstructed_from_cTable :
    (List.range 21).map BfromTable = publishedB := by
  native_decide

theorem publishedB_length : publishedB.length = 21 := by native_decide

def B (u : ℕ) : ℕ := publishedB.getD u 0

theorem B_values :
    (List.range 21).map B = publishedB := by native_decide

theorem B_step_monotone : ∀ u < 20, B u + 1 ≤ B (u + 1) := by
  native_decide

def fourTrailCandidates (u : ℕ) : List ℕ :=
  (List.range (u + 1)).flatMap fun u1 =>
    (List.range (u + 1)).flatMap fun u2 =>
      (List.range (u + 1)).flatMap fun u3 =>
        (List.range (u + 1)).filterMap fun u4 =>
          if u1 + u2 + u3 + u4 = u
          then some (B u1 + B u2 + B u3 + B u4)
          else none

def C4 (u : ℕ) : ℕ := (fourTrailCandidates u).foldl max 0

theorem C4_values : (List.range 6).map C4 = [16,17,19,20,22,23] := by
  native_decide

theorem m1_capacity_is_strict : ∀ u ≤ 5, C4 u < 20 + u := by
  native_decide

/-- Arithmetic part of Lemma 6.2.  The externally audited local premise is
kept as an explicit hypothesis. -/
theorem reset_capacity_from_local {k tau u X J N5 : ℕ}
    (components : k = N5 + X + J)
    (local_phase_bound : N5 ≤ 4 * tau + 2 * X)
    (hole_budget : 2 * X + J ≤ u) :
    k ≤ 4 * tau + (3 * u) / 2 := by
  omega

theorem genus_one_B_is_strict : ∀ u ≤ 8, B u < 18 + u := by
  native_decide

theorem m4_B_is_strict_after_r6 : ∀ r, 7 ≤ r → r ≤ 20 →
    B (20 - r) < 28 - r := by
  native_decide

def m3OneDefectMaxima : List ℕ :=
  [26,25,24,23,22,21,20,18,17,15,14,12,11,9,8]

theorem m3_one_defect_comparisons : ∀ r < 15,
    m3OneDefectMaxima.getD r 0 < 27 - r := by
  native_decide

def m2OneDefectMaximaFromR2 : List ℕ := [23,22,20,19,17,16,13,12]

theorem m2_one_defect_comparisons : ∀ i < 8,
    m2OneDefectMaximaFromR2.getD i 0 < 24 - i := by
  native_decide

/-- Equations (5.4)--(5.5) once the face count and fragmentation identity
have been established. -/
theorem coarsened_trail_and_gap_counts {p eta a g h b s : ℕ}
    (hp : p = eta + 1)
    (hs : s = a - 2 * g)
    (hb : b = a - 2 * g + h) :
    p + h + s = eta + 1 + b ∧ h + s = b := by
  omega

/-- Numerical part of the forest-payload formula. -/
theorem forest_payload_count {v H : ℕ}
    (hv : 1 ≤ v) (hH : H ≤ 4) :
    (5 * v - H) - (v - 1) = 4 * v + 1 - H ∧
    (4 * v + 1 - H) - (5 - H) = 4 * (v - 1) := by
  omega

end Superperm6
