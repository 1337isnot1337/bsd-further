/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Compare

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open MeasureTheory
open scoped Classical

instance (K : Type) [Field K] : (Tariff.cold K).Full := ⟨False.elim⟩

end OAI.NumberTheory.HeckeWeil.T
