import OAI
import Lean.Elab.Command
import Lean.Util.CollectAxioms

-- Check the solutions, never the reference statements in ComparatorChallenges.
open Lean in
run_cmd do
  let targets := #[
    ``OAI.NumberTheory.EllipticCurve.BSD.strong_bsd,
    ``WeierstrassCurve.Affine.Rat.strongBSD,
    ``OAI.AlgebraicGeometry.AbelianVariety.birchSwinnertonDyer,
    ``OAI.AlgebraicGeometry.AbelianVariety.exists_hasseWeilLFunction_and_nonvanishing,
    ``OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7.equivariant_bsd_rank,
    ``OAI.NumberTheory.EllipticCurve.LSeries.riemann_hypothesis,
    ``OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.conjugate_eigenform_ranks,
    ``OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Equidistribution.sato_tate,
    ``OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.monodromy_independence,
    ``OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.prescribed_sha,
    ``OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.kato_main_conjecture
  ]
  for target in targets do
    let some (.thmInfo _) := (← getEnv).find? target
      | throwError m!"expected a theorem at {target}"
    let used ← collectAxioms target
    for ax in used do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unexpected axiom {ax} in {target}"
    logInfo m!"{target} uses {used}"
