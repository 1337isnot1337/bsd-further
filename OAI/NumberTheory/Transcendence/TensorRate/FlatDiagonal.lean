/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth
public import Mathlib.Analysis.Normed.Affine.Isometry

/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
Sources in OAI/LinearAlgebra/SpectralBooks:
CenteredFlatLaw AffinePatch AngularWidth FlatLaw

Citations in source comments (e.g. “manuscript”) as in those originals.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.TensorRate

/-! # Invariance of Gaussian mean width under affine isometries -/

open MeasureTheory ProbabilityTheory DiagonalPrice

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/--
Embedding the sites linearly and isometrically preserves their mean width,
including when the ambient dimension increases.
-/
theorem W_linearIsometry [DecidableEq F] (i : E →ₗᵢ[ℝ] F) (T : Finset E)
    : W (T.image i) = W T := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  let p := ContinuousLinearMap.adjoint i.toContinuousLinearMap
  have hmap : (stdGaussian F).map p = stdGaussian E := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply, integral_map p.continuous.aemeasurable (by fun_prop)]
    simp only [p, ContinuousLinearMap.adjoint_inner_left]
    change charFun (stdGaussian F) (i t) = charFun (stdGaussian E) t
    simp [charFun_stdGaussian]
  have heq (u : F) : support (T.image i) (hT.image _) u = support T hT (p u) := by
    simp only [support, Finset.sup'_image, Function.comp_apply, p,
      ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap]
  have h :=
    integral_map p.continuous.aemeasurable (f := support T hT) (μ := stdGaussian F) (by
      rw [hmap]
      exact (integrable_support T hT).aestronglyMeasurable)
  rw [hmap] at h
  simp only [W_eq (hT.image _), W_eq hT, heq, h]

/-- The mean width is invariant under affine isometric embeddings. -/
theorem W_affineIsometry [DecidableEq F] (i : E →ᵃⁱ[ℝ] F) (T : Finset E)
    : W (T.image i) = W T := by
  have heq : T.image i = (T.image i.linearIsometry).image (i 0 + ·) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    simpa [add_comm] using i.map_vadd (0 : E) x
  rw [heq, W_translate, W_linearIsometry]

end OAI.NumberTheory.Transcendence.TensorRate
