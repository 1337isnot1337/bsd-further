/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Cube.Base
public import OAI.NumberTheory.HeckeWeil.T.Coffer.Discount
import OAI.NumberTheory.HeckeWeil.T.Cube.Proof
import OAI.NumberTheory.HeckeWeil.T.Coffer.Short
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Mask

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice Cube.FlatGrid

variable {E : Type}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

public theorem exists_fence [Laws] (K : Type) [Field K] [NumberField K]
    (seed : ∃ h : Price ℚ E, h.d = dist) :
    ∃ H : Price K E, H.d = dist ∧ Homog H ∧ ∀ [Ports K], IsEmpty (Discount H) := by
  obtain ⟨u, hu⟩ := seed
  obtain ⟨q, g⟩ := extend_field (Rat.castHom K) u
  let := Cube.Geodesic.geometry (Classical.arbitrary (K →+* ℂ))
  obtain ⟨H, h⟩ := base ⟨q, (extended_d _ u q g).trans hu⟩
  refine ⟨H, h.dist, h.homog, ?_⟩
  intro
  simpa only [Cube.Geodesic.pull_id] using fence_square H h.dist (square h) id

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
