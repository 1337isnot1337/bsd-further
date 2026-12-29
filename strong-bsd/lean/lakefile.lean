import Lake
open Lake DSL

-- Use the upstream elaboration options for the family 387 sources.
package «strong-bsd» where
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib OAI

lean_lib OAI.NumberTheory.BirchSwinnertonDyer where
  globs := #[.submodules `OAI.NumberTheory.BirchSwinnertonDyer]
  leanOptions := #[⟨`backward.isDefEq.respectTransparency, false⟩]

lean_lib ComparatorChallenges where
  globs := #[`ComparatorChallenges.+]
