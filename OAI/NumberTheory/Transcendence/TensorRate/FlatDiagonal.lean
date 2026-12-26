/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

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

/-! # Gaussian mean width under isometries and scaling -/

open MeasureTheory ProbabilityTheory DiagonalPrice

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/--
Embedding the sites linearly and isometrically preserves their mean width,
including when the ambient dimension increases.
-/
theorem width_linearIsometry [DecidableEq F] (i : E →ₗᵢ[ℝ] F) (T : Finset E)
    : width (T.image i) = width T := by
  borelize E F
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
  simp only [width_eq (hT.image _), width_eq hT, heq, h]

/-- An isometry of Euclidean spaces is a linear isometry followed by a translation. -/
theorem width_isometry [DecidableEq F] {f : E → F} (hf : Isometry f) (T : Finset E)
    : width (T.image f) = width T := by
  let i := hf.affineIsometryOfStrictConvexSpace
  have heq : T.image f = (T.image i.linearIsometry).image (i 0 + ·) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    change i x = i 0 + i.linearIsometry x
    simpa [add_comm] using i.map_vadd (0 : E) x
  rw [heq, width_translate, width_linearIsometry]

private theorem width_smul_of_nonneg [DecidableEq E] (S : Finset E) {a : ℝ} (ha : 0 ≤ a)
    : width (S.image (a • ·)) = a * width S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  borelize E
  simp only [width_eq (hS.image _), width_eq hS, support_smul S hS _ ha, integral_const_mul]
  exact mul_left_comm ..

theorem width_smul [DecidableEq E] (r : ℝ) (S : Finset E)
    : width (S.image (r • ·)) = |r| * width S := by
  rcases le_total 0 r with h | h
  · rw [width_smul_of_nonneg _ h, abs_of_nonneg h]
  · rw [← width_isometry (f := Neg.neg) isometry_neg, Finset.image_image,
      show Neg.neg ∘ (r • ·) = ((-r) • · : E → E) by ext; simp,
      width_smul_of_nonneg _ (neg_nonneg.mpr h), abs_of_nonpos h]

end OAI.NumberTheory.Transcendence.TensorRate
