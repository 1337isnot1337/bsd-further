/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Sum

public section

namespace OAI.NumberTheory.HeckeWeil.Prism

open OAI.NumberTheory.Transcendence.Tensor T Real MeasureTheory ProbabilityTheory

/-- Uniform bound for the error in the Gaussian displacement formula, in call metric. -/
class WireAPI : Prop where
  vol_sub_call
    : ∃ C : ℝ,
      0 ≤ C
        ∧ ∀ (R : Type) [Finite R] [Nonempty R] (P : Price Site (Tariff.cold ℚ)) (a : Plane),
          let L := log (Nat.card R)
          |P.vol 1 (Gen.concat ∅ (fun i : Bool => Gen.wire ℚ R (if i then 0 else a)))
            - ∫ z : ℝ, (‖a‖ * √L * z)⁺ ∂gaussianReal 0 1|
            ≤ C * ‖a‖ * log (2 + L)

end OAI.NumberTheory.HeckeWeil.Prism
