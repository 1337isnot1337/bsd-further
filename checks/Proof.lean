import OAI.NumberTheory.BSD.WeakBSD
import Lean.Util.CollectAxioms

-- Check the conclusion without relying on either of the project's BSD definitions.
example (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point :=
  WeierstrassCurve.Affine.Rat.weakBSD E

open Lean in
run_cmd do
  let used ← collectAxioms ``WeierstrassCurve.Affine.Rat.weakBSD
  for ax in used do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

#print axioms WeierstrassCurve.Affine.Rat.weakBSD
