/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Momentum.Defs
import OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian

/-!
# Momentum shells by Gaussian content
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits.DeskTheory.Proof

namespace OAI.NumberTheory.BSD.RADCOM.Fan
open Set MeasureTheory Filter ProbabilityTheory Real OAI.NumberTheory.RankCircuits.Momentum
open scoped RealInnerProductSpace ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

local notation "c₀" => Real.sqrt (2 * Real.pi)

lemma integral_inv_Ioo {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    IntegrableOn (fun t => t⁻¹) (Ioo a b) ∧
      (∫ t in Ioo a b, t⁻¹) = Real.log (b / a) := by
  constructor
  · have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc a b) :=
      continuousOn_inv₀.mono fun _ h => (ha.trans_le h.1).ne'
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
      integral_inv_of_pos ha (ha.trans_le hb)]

-- On a ray with nonzero projection the shell cuts out H / b < t < H / a.
-- The ratio of the endpoints is independent of the ray.
private lemma radial_integral {a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
    {r x : X} (hx : ⟪r, x⟫ ≠ 0)
    {S : Set X} (hS : S = {y | |⟪r, y⟫| ∈ Ioo a b})
    {f : X → ℝ} (hm : ∀ (t : ℝ), 0 < t → ∀ y, f (t • y) = t * f y) :
    IntegrableOn (fun t => S.indicator f (scaleInv t • x)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), S.indicator f (scaleInv t • x)) =
        (c₀ * f x) * Real.log (b / a) := by
  have hc : 0 < c₀ := by positivity
  have hb' := ha.trans_le hb
  let H := c₀ * |⟪r, x⟫|
  have hH : 0 < H := mul_pos hc (abs_pos.mpr hx)
  have sub : Ioo (H / b) (H / a) ⊆ Ioi 0 := fun _ h => (div_pos hH hb').trans h.1
  have point (t : ℝ) (ht : 0 < t) :
      S.indicator f (scaleInv t • x) =
        (Ioo (H / b) (H / a)).indicator (fun u => (c₀ * f x) * u⁻¹) t := by
    have hp : 0 < scaleInv t := div_pos hc ht
    have mem : scaleInv t • x ∈ S ↔ t ∈ Ioo (H / b) (H / a) := by
      rw [hS, mem_ofPred_eq, real_inner_smul_right, abs_mul, abs_of_pos hp,
        scaleInv, div_mul_eq_mul_div, mem_Ioo, mem_Ioo, div_lt_iff₀ ht, lt_div_iff₀ ht,
        lt_div_iff₀ ha, div_lt_iff₀ hb', mul_comm a, mul_comm b, and_comm]
    have value : f (scaleInv t • x) = (c₀ * f x) * t⁻¹ := by
      rw [hm _ hp, scaleInv, div_mul_eq_mul_div, div_eq_mul_inv]
    classical
    simp only [indicator_apply, mem, value]
  obtain ⟨hi, he⟩ := integral_inv_Ioo (div_pos hH hb') (div_le_div_of_nonneg_left hH.le ha hb)
  constructor
  · refine IntegrableOn.congr_fun ?_ (fun t ht => (point t ht).symm) measurableSet_Ioi
    rw [integrableOn_indicator_iff measurableSet_Ioo, inter_eq_self_of_subset_left sub]
    exact Integrable.const_mul hi _
  · rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => point t ht),
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right sub,
      integral_const_mul, he, div_div_div_cancel_left' _ _ hH.ne']

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/--
Integrate any measurable Gaussian-integrable degree-one homogeneous function
over an axial shell in the momentum measure.
-/
theorem shell_integral
    {a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
    {r : X} (hr : r ≠ 0)
    {S : Set X} (hS : S = {x | |⟪r, x⟫| ∈ Ioo a b})
    {f : X → ℝ} (mf : Measurable f) (ig : Integrable f (stdGaussian X))
    (hm : ∀ (t : ℝ), 0 < t → ∀ x, f (t • x) = t * f x)
    : IntegrableOn f S (Λ X)
      ∧ ∫ x in S, f x ∂(Λ X) = Real.log (b / a) * (c₀ * ∫ x, f x ∂(stdGaussian X)) := by
  have Smeas : MeasurableSet S := hS ▸ (measurableSet_Ioo.preimage (by fun_prop))
  have Ssub : S ⊆ {0}ᶜ := by
    rw [hS]
    rintro _ hx rfl
    simpa [ha.not_gt] using hx.1
  rw [Λ, IntegrableOn, Measure.restrict_restrict Smeas, inter_eq_self_of_subset_left Ssub]
  let D : X × ℝ → X := fun p => scaleInv p.2 • p.1
  have dm : Measurable D := by unfold D scaleInv; fun_prop
  let g := fun (p : X × ℝ) => S.indicator f (D p)
  have gm : Measurable g := (mf.indicator Smeas).comp dm
  let ν := volume.restrict (Ioi (0 : ℝ))
  have slices
      : ∀ᵐ x ∂(stdGaussian X),
        Integrable (fun t => g (x,t)) ν ∧
        (∫ t, g (x,t) ∂ν) = (c₀ * f x) * Real.log (b/a) ∧
        (∫ t, ‖g (x,t)‖ ∂ν) = ‖c₀ * f x‖ * Real.log (b/a) := by
    filter_upwards [Gaussian.projection_ae hr] with x hx
    obtain ⟨hi, he⟩ := radial_integral ha hb hx hS hm
    have norm_hm (t : ℝ) (ht : 0 < t) (y : X) : ‖f (t • y)‖ = t * ‖f y‖ := by
      rw [hm t ht, norm_mul, Real.norm_of_nonneg ht.le]
    refine ⟨hi, he, ?_⟩
    simp only [g, D, ν, norm_indicator_eq_indicator_norm, norm_mul,
      Real.norm_of_nonneg (show 0 ≤ c₀ by positivity)]
    exact (radial_integral ha hb hx hS (f := fun y => ‖f y‖) norm_hm).2
  have igg : Integrable g ((stdGaussian X).prod ν) := by
    rw [integrable_prod_iff gm.aestronglyMeasurable]
    exact ⟨
      slices.mono fun _ h => h.1,
      ((ig.const_mul c₀).norm.mul_const (Real.log (b / a))).congr
        (slices.mono fun _ h => h.2.2.symm)
    ⟩
  constructor
  · exact (integrable_indicator_iff Smeas).mp
      ((integrable_map_measure (mf.indicator Smeas).aestronglyMeasurable dm.aemeasurable).mpr igg)
  · rw [← integral_indicator Smeas,
      integral_map dm.aemeasurable (mf.indicator Smeas).aestronglyMeasurable, integral_prod g igg,
      integral_congr_ae (slices.mono fun _ h => h.2.1), integral_mul_const, integral_const_mul,
      mul_comm]

lemma gauss_posPart_inner (u : X) :
    c₀ * (∫ x, ⟪u, x⟫⁺ ∂(stdGaussian X)) = ‖u‖ := by
  classical
  simpa only [Gaussian.width_eq, Gaussian.ins (Finset.singleton_nonempty _),
    Gaussian.support_one, inner_zero_left, dist_zero_right, posPart_def] using
    Transcendence.TensorRate.width_pair u 0

lemma shell_posPart_inner {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) {r : X} (hr : r ≠ 0)
    {S : Set X} (hS : S = {x | |⟪r, x⟫| ∈ Ioo a b}) (u : X) :
    IntegrableOn (fun x => ⟪u, x⟫⁺) S (Λ X) ∧
    (∫ x in S, ⟪u, x⟫⁺ ∂(Λ X)) = Real.log (b/a) * ‖u‖ := by
  rw [← gauss_posPart_inner]
  refine shell_integral ha hb hr hS (by fun_prop) (Gaussian.integ u).pos_part ?_
  intro t ht x
  rw [real_inner_smul_right, posPart_def, posPart_def, mul_max_of_nonneg _ _ ht.le, mul_zero]

end OAI.NumberTheory.BSD.RADCOM.Fan
