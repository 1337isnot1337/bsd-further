module
import OAI.NumberTheory.HeckeWeil.Flats.Induction
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square

namespace OAI.NumberTheory.HeckeWeil.Flats
open OAI.NumberTheory.Transcendence
open Schanuel.TensorPrice

theorem fromLine [Press.FeedbackAPI] [SpeedAPI] [DiagonalAPI] [BarrierAPI]
    (geometry : Tensor.WireGeometry.PriceGeometry) : API := by
  let := @OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates geometry
  exact inductionAPI Laws.line

#print axioms fromLine
#print axioms inductionAPI
#print axioms Laws.line
end OAI.NumberTheory.HeckeWeil.Flats
