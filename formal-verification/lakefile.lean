import Lake

open Lake DSL

require VersoBlueprint from git
  "https://github.com/leanprover/verso-blueprint" @ "v4.30.0"

-- Keep mathlib last so its compatible transitive revisions take precedence.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0"

package superperm6 where
  version := v!"1.0.0"
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib Superperm6

@[default_target]
lean_lib Section57Closure

lean_lib superperm6 where
  srcDir := "blueprint"
