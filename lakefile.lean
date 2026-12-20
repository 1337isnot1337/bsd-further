import Lake
open Lake DSL

package «bsd-reduced» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI

private def radcomOptions : Array LeanOption := #[
  ⟨`backward.isDefEq.respectTransparency, false⟩,
  ⟨`backward.inferInstanceAs.wrap.reuseSubInstances, false⟩
]

lean_lib OAI.NumberTheory.BSD.RADCOM where
  leanOptions := radcomOptions

lean_lib OAI.NumberTheory.BSD.RADCOM.Chase where
  leanOptions := radcomOptions
  precompileModules := true

lean_lib ComparatorChallenges where globs := #[`ComparatorChallenges.+]

@[default_target]
lean_lib WeakBSD where
  roots := #[`OAI.NumberTheory.BSD.WeakBSD]
