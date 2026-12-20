/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor

public theorem OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws.hwAssembled :
    OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Laws := by
  exact @OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.of_estimates WireGeometry.PriceGeometry.assemblyStep
