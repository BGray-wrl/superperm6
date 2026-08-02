# Formalization review by Alok Singh

[Alok Singh](https://alok.github.io) has read and believes the Lean code to be
a correct formalization.

The review covered the mathematical interface from six-symbol words through
the final theorem:

- `Symbol6`, `Perm6`, `Word`, `permWord`, `Occurs`, `IsSuperpermutation`, and
  `IsMinimumLength`;
- both directions of the exact word-to-Hamiltonian-path formulation;
- the explicit length-872 witness and the route-weight-865 lower-bound
  boundary;
- the route-to-registry reduction and the Section 5--7 closure assembled by
  `Superperm6.main_theorem`.

The assessment treats the trust boundary stated by the repository as part of
the artifact.  The structural proofs use Lean and mathlib's standard logical
axioms.  Finite computations discharged with `native_decide` additionally
trust Lean's native evaluator and code generator through theorem-specific
evaluation axioms.  The external Python supplement is corroboration rather
than a dependency of `Superperm6.main_theorem`.

The review also checked that the development contains no `sorry` or
hand-written axiom declaration, that the axiom-audit targets expose the native
evaluation dependencies, and that the project builds on its pinned Lean
4.30.0 toolchain.
