/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The standard Gaussian on the plane, in Cartesian coordinates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win.Phys

open OAI.NumberTheory.Transcendence.Tensor
open MeasureTheory ProbabilityTheory Real

/-- Standard Gaussian density. -/
def rho (z : Plane) : ℝ := exp (-‖z‖ ^ 2 / 2) / (2 * π)

@[fun_prop] lemma measurable_rho : Measurable rho := by unfold rho; fun_prop

lemma rho_pos (z) : 0 < rho z := by unfold rho; positivity

private lemma rho_pair (x y : ℝ) :
    gaussianPDF 0 1 x * gaussianPDF 0 1 y = ENNReal.ofReal (rho !₂[x, y]) := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  simp [gaussianPDFReal, rho, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, add_div, exp_add]
  field_simp
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity), mul_comm]

lemma gaussian_plane :
    stdGaussian Plane = volume.withDensity (fun z => ENNReal.ofReal (rho z)) := by
  have m : MeasurePreserving (fun z : ℝ × ℝ => !₂[z.1, z.2])
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (stdGaussian Plane) :=
    MeasurePreserving.comp ⟨(PiLp.volume_preserving_toLp _).measurable, map_pi_eq_stdGaussian⟩
      ((measurePreserving_finTwoArrow _).symm _)
  ext s hs
  rw [← m.map_eq, Measure.map_apply m.measurable hs, gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF ..) (measurable_gaussianPDF ..),
    withDensity_apply _ (m.measurable hs), withDensity_apply _ hs]
  simp only [rho_pair]
  have volume_plane : MeasurePreserving (fun z : ℝ × ℝ => !₂[z.1, z.2]) :=
    (PiLp.volume_preserving_toLp _).comp ((volume_preserving_finTwoArrow ℝ).symm _)
  conv_rhs => rw [← volume_plane.map_eq]
  rw [setLIntegral_map hs measurable_rho.ennreal_ofReal volume_plane.measurable]
  rfl

lemma integrable_rho_iff {f : Plane → ℝ} :
    Integrable (fun z => rho z * f z) ↔ Integrable f (stdGaussian Plane) := by
  rw [gaussian_plane, integrable_withDensity_iff_integrable_smul'
    measurable_rho.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (rho_pos _).le]

lemma integral_rho (f : Plane → ℝ) :
    ∫ z, rho z * f z = ∫ z, f z ∂stdGaussian Plane := by
  rw [gaussian_plane, integral_withDensity_eq_integral_toReal_smul
    measurable_rho.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (rho_pos _).le]

end OAI.NumberTheory.HeckeWeil.Win.Phys
