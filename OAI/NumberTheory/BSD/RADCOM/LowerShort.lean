/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Model
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Modulus

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

open C09.Energy

/--
The two estimates used for the short model. The ramp law only needs
to hold for the rotation carrying the actual price and collision laws.
-/
structure PrimeEstimates (tr : Nat.Primes → ℤ) (a : ℕ) : Prop where
  rankin : RankinBound tr
  ramps {B : EvalBase.{1}} {G : QGroup} (m : Model B G)
    : G.Full → m.R.Trace tr → OAI.NumberTheory.RankCircuits.Zeta.RH ℚ → RampLaw tr a

def LowerShort : Prop :=
  ∀ (W : Curve) (a : ℕ),
    0 < a → PrimeEstimates W.tr a
      → ∃ P : Fin a → W.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

end OAI.NumberTheory.BSD.RADCOM
