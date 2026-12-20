/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.API
public import OAI.NumberTheory.HeckeWeil.T.Exact.Exists
public import OAI.NumberTheory.HeckeWeil.Flats.Spec

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Arith
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

variable [Flats.API]
open Schanuel

lemma anchor [Nontrivial E] : ∃ H : ExactPrice E K, Anchor H := by
  apply anchor_exists
  obtain ⟨p, h⟩ := Flats.API.exists_price (Module.finrank ℝ E)
  refine ⟨p.pull (stdOrthonormalBasis ℝ E).repr, ?_⟩
  funext x y
  rw [TensorPrice.Price.d_pull, h]
  exact LinearIsometryEquiv.dist_map _ _ _

instance : TargetAPI where
  anchors := fun _ _ _ _ _ _ _ _ => anchor

end OAI.NumberTheory.HeckeWeil.T
