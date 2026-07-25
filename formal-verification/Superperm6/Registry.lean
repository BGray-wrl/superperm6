import Superperm6.Frontier

/-!
# The defect-four structural registry

The topological Euler formula and the cover-to-row bridge are not assumed in
this file.  Instead, this file verifies every finite arithmetic conclusion
*conditional on* the equations extracted from those structural arguments.
In particular it reconstructs the 21 published tuple families and all 152
family/`r` cases inside Lean.
-/

namespace Superperm6

structure StructuralFamily where
  m : Fin 5
  a : Fin 5
  b : Fin 5
  eta : Fin 5
  g : Fin 5
  h : Fin 5
  deriving DecidableEq, Fintype

def StructuralFamily.valid (x : StructuralFamily) : Prop :=
  x.m.val + x.a.val + x.b.val + x.eta.val = 4 ∧
  2 * x.g.val ≤ x.a.val ∧
  x.b.val + 2 * x.g.val = x.a.val + x.h.val ∧
  x.a.val ≤ 5 * x.m.val

instance (x : StructuralFamily) : Decidable x.valid :=
  inferInstanceAs (Decidable
    (x.m.val + x.a.val + x.b.val + x.eta.val = 4 ∧
      2 * x.g.val ≤ x.a.val ∧
      x.b.val + 2 * x.g.val = x.a.val + x.h.val ∧
      x.a.val ≤ 5 * x.m.val))

def validFamilies : Finset StructuralFamily :=
  Finset.univ.filter StructuralFamily.valid

/-- The rows printed in Table 1 of the manuscript, in table order. -/
def publishedFamilies : List StructuralFamily :=
  [ ⟨0, 0, 0, 4, 0, 0⟩,
    ⟨0, 0, 1, 3, 0, 1⟩,
    ⟨0, 0, 2, 2, 0, 2⟩,
    ⟨0, 0, 3, 1, 0, 3⟩,
    ⟨0, 0, 4, 0, 0, 4⟩,
    ⟨1, 0, 0, 3, 0, 0⟩,
    ⟨1, 0, 1, 2, 0, 1⟩,
    ⟨1, 0, 2, 1, 0, 2⟩,
    ⟨1, 0, 3, 0, 0, 3⟩,
    ⟨1, 1, 1, 1, 0, 0⟩,
    ⟨1, 1, 2, 0, 0, 1⟩,
    ⟨1, 2, 0, 1, 1, 0⟩,
    ⟨1, 2, 1, 0, 1, 1⟩,
    ⟨2, 0, 0, 2, 0, 0⟩,
    ⟨2, 0, 1, 1, 0, 1⟩,
    ⟨2, 0, 2, 0, 0, 2⟩,
    ⟨2, 1, 1, 0, 0, 0⟩,
    ⟨2, 2, 0, 0, 1, 0⟩,
    ⟨3, 0, 0, 1, 0, 0⟩,
    ⟨3, 0, 1, 0, 0, 1⟩,
    ⟨4, 0, 0, 0, 0, 0⟩ ]

theorem publishedFamilies_length : publishedFamilies.length = 21 := by native_decide
theorem publishedFamilies_nodup : publishedFamilies.Nodup := by native_decide

/-- Exhaustive reconstruction of the 21-family table from `D=4` and
`b + 2g = a + h`. -/
theorem validFamilies_eq_published :
    validFamilies = publishedFamilies.toFinset := by
  native_decide

theorem valid_family_count : validFamilies.card = 21 := by native_decide

structure RegistryCandidate where
  family : StructuralFamily
  r : Fin 21
  deriving DecidableEq, Fintype

def RegistryCandidate.valid (x : RegistryCandidate) : Prop :=
  x.family.valid ∧
  x.family.a.val ≤ x.r.val ∧
  x.r.val ≤ 5 * x.family.m.val ∧
  (x.family.m.val = 0 → x.r.val = 0)

instance (x : RegistryCandidate) : Decidable x.valid :=
  inferInstanceAs (Decidable
    (x.family.valid ∧ x.family.a.val ≤ x.r.val ∧
      x.r.val ≤ 5 * x.family.m.val ∧
      (x.family.m.val = 0 → x.r.val = 0)))

def registryCases : Finset RegistryCandidate :=
  Finset.univ.filter RegistryCandidate.valid

def cleanM0Family : StructuralFamily := ⟨0, 0, 0, 4, 0, 0⟩

def isCleanM0Case (x : RegistryCandidate) : Prop :=
  x.family = cleanM0Family ∧ x.r.val = 0

instance (x : RegistryCandidate) : Decidable (isCleanM0Case x) :=
  inferInstanceAs (Decidable (x.family = cleanM0Family ∧ x.r.val = 0))

def generatedRegistryCases : Finset RegistryCandidate :=
  registryCases.filter fun x => ¬isCleanM0Case x

theorem registry_case_count : registryCases.card = 152 := by native_decide
theorem generated_registry_case_count : generatedRegistryCases.card = 151 := by
  native_decide

def registryCasesWithM (m : Fin 5) : Finset RegistryCandidate :=
  registryCases.filter fun x => x.family.m = m

theorem registry_m0_case_count : (registryCasesWithM 0).card = 5 := by native_decide
theorem registry_m1_case_count : (registryCasesWithM 1).card = 42 := by native_decide
theorem registry_m2_case_count : (registryCasesWithM 2).card = 52 := by native_decide
theorem registry_m3_case_count : (registryCasesWithM 3).card = 32 := by native_decide
theorem registry_m4_case_count : (registryCasesWithM 4).card = 21 := by native_decide

/-- Every arithmetically valid registry case reconstructs a loss-149 profile.
This does not assert that the structural equations apply to every cheap cover;
that implication belongs to the explicit lower-bound boundary. -/
theorem structural_case_is_frontier {m a b eta g h r : ℕ}
    (hD : m + a + b + eta = 4)
    (hgenus : 2 * g ≤ a)
    (hfaces : b + 2 * g = a + h)
    (ha : a ≤ r) (hr : r ≤ 5 * m) :
    let k := 24 + m - r + a
    let q := k + b
    let p := eta + 1
    r + q + p = 29 ∧
    1 ≤ p ∧ p ≤ q ∧
    24 + ceilDivFive r ≤ r + q := by
  dsimp
  have hm : m ≤ 4 := by omega
  have hr20 : r ≤ 20 := by omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  · interval_cases r <;> norm_num [ceilDivFive] <;> omega

/-- Hole, component, chain, and path formulas (4.2), checked purely as
integer algebra under the definitions of `m,a,b,eta`. -/
theorem registry_parameter_formulas {M r k q p m a b eta : ℕ}
    (hM : M = 24 + m)
    (ha : r = M - k + a)
    (hrank : k ≤ M)
    (hrM : r ≤ M)
    (hq : q = k + b)
    (hp : p = eta + 1) :
    5 * M - (120 + r) = 5 * m - r ∧
    k = 24 + m - r + a ∧
    q = (24 + m - r + a) + b ∧
    p = eta + 1 := by
  omega

end Superperm6
