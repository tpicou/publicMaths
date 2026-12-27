import Lake
open Lake DSL

package Maths where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target] lean_lib Maths where
  roots := #[`Maths, `ReadIntermittent, `replay]

lean_lib OAI where
  srcDir := "vendor"
  globs := #[.submodules `OAI.Analysis.MassAction]
