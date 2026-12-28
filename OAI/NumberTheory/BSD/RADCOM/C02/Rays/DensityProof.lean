/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.MeasureTheory.Order.Group.Lattice
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Density
import OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian
import OAI.NumberTheory.RankCircuits.Momentum.Homogeneous
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Angular density of momentum

With orthogonal unit coordinates $r,z$, we find the law of $(r,z/|r|)$.
The angular Gaussian calculation uses differentiation of three-site width,
rather than integrating a Gaussian density. This works directly in the
larger price ambient.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Fan

open OAI.NumberTheory.RankCircuits.Momentum OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Classical

def leg (x : ℝ) := Real.sqrt (1 + x ^ 2)
def component (x : ℝ) := x / leg x
def fraction (x : ℝ) := (1 + component x) / 2

lemma leg_pos (x : ℝ) : 0 < leg x := by unfold leg; positivity
lemma leg_sq (x : ℝ) : leg x ^ 2 = 1 + x^2 := Real.sq_sqrt (by positivity)

lemma leg_deriv (x : ℝ) : HasDerivAt leg (component x) x := by
  convert (((hasDerivAt_id' x).pow 2).const_add 1).sqrt (by dsimp; positivity) using 1 <;> try rfl
  simp [component,leg]
  field_simp

lemma fraction_deriv (x : ℝ) : HasDerivAt fraction (speed x / 2) x := by
  have d : HasDerivAt component (speed x) x := by
    have h := leg_pos x
    convert (hasDerivAt_id' x).div (leg_deriv x) h.ne' using 1 <;> try rfl
    change (leg x ^ 3)⁻¹ = _
    rw [component]
    field_simp
    nlinarith [leg_sq x]
  exact (d.const_add 1).div_const 2

lemma component_end : Tendsto component atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.sqrt (x⁻¹ ^ 2 + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2 |>.add_const 1).sqrt
  have t := h.inv₀ one_ne_zero
  rw [inv_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [show x⁻¹ ^ 2 + 1 = (1 + x^2) / x^2 by field_simp]
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq hx.le, inv_div]
  rfl

lemma fraction_top : Tendsto fraction atTop (𝓝 1) := by
  have h := (component_end.const_add 1).div_const 2
  norm_num at h
  exact h

lemma fraction_bot : Tendsto fraction atBot (𝓝 0) := by
  have h := (((component_end.comp tendsto_neg_atBot_atTop).neg).const_add 1).div_const 2
  unfold fraction
  simpa [Function.comp_def,component,leg, neg_div] using h

lemma speed_int : Integrable (fun x => speed x / 2) := by
  suffices i : Integrable speed from i.div_const _
  refine integrable_inv_one_add_sq.mono' continuous_speed.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (speed_pos x).le, speed]
  apply inv_anti₀ (by positivity)
  change 1 + x^2 ≤ leg x ^ 3
  rw [← leg_sq]
  exact pow_le_pow_right₀ (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))) (by decide)

lemma slope_apply {s} (hs : MeasurableSet s) :
    slope s = ENNReal.ofReal (∫ x in s, speed x / 2) := by
  rw [slope, withDensity_apply _ hs,
    ofReal_integral_eq_lintegral_ofReal speed_int.integrableOn
      (.of_forall fun x => half_pos (speed_pos x) |>.le)]

lemma slope_prob : IsProbabilityMeasure slope :=
  ⟨by
    rw [slope_apply MeasurableSet.univ, setIntegral_univ,
      integral_of_hasDerivAt_of_tendsto fraction_deriv speed_int fraction_bot fraction_top,
      sub_zero, ENNReal.ofReal_one]⟩

lemma slope_Iic (b) : slope (Iic b) = ENNReal.ofReal (fraction b) := by
  rw [slope_apply measurableSet_Iic, integral_Iic_of_hasDerivAt_of_tendsto
    (fraction_deriv b).continuousAt.continuousWithinAt (fun x _ => fraction_deriv x)
    speed_int.integrableOn fraction_bot, sub_zero]

lemma slope_short {a b : ℝ} (h : a ≤ b) : slope.real (Ioo a b) ≤ (b-a)/2 := by
  rw [Measure.real, slope_apply measurableSet_Ioo]
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x => (half_pos (speed_pos x)).le))]
  calc
    _ ≤ ∫ _ in Ioo a b, (1:ℝ)/2 := integral_mono speed_int.integrableOn
      (integrableOn_const (by simp)) (fun x => by gcongr; exact speed_le x)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioo_of_le h, smul_eq_mul]; ring

section
variable {x y : Base} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫ = 0)

def ratio (x y : Base) (q : Base) : ℝ := ⟪y,q⟫ / |⟪x,q⟫|

lemma ratio_meas (x y) : Measurable (ratio x y) := by unfold ratio; fun_prop

local notation "c" => Real.sqrt (2 * Real.pi)
local notation "γ" => stdGaussian Base

include hx hy hxy in
lemma dist_leg (b t : ℝ) :
    dist (t • x) (y + (1-b) • x) = leg (b+t-1) := by
  rw [dist_eq_norm, show t • x - (y + (1-b) • x) = (b+t-1) • x - y by module]
  rw [← sq_eq_sq₀ (norm_nonneg _) (leg_pos _).le, leg_sq, norm_sub_sq_real, norm_smul,
    hx, hy, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left, hxy]
  ring

lemma triangle_subgradient (r z b t : ℝ) :
    (t-1) * (if z / |r| ≤ b then r⁺ else 0) ≤
      max (t*r) (max (z+(1-b)*r) 0) - max r (max (z+(1-b)*r) 0) := by
  rcases le_or_gt r 0 with h|h
  · rw [posPart_eq_zero.mpr h, ite_self, mul_zero,
      max_eq_right (h.trans (le_max_right _ _)), sub_nonneg]
    exact le_max_right ..
  simp only [abs_of_pos h, posPart_eq_self.mpr h.le, div_le_iff₀ h]
  split
  · rw [max_eq_left (show max (z+(1-b)*r) 0 ≤ r from max_le (by linarith) h.le), sub_mul, one_mul]
    gcongr
    exact le_max_left ..
  · rw [mul_zero, sub_nonneg, max_eq_right (show r ≤ max (z+(1-b)*r) 0 from
        le_trans (by linarith : r ≤ z+(1-b)*r) (le_max_left ..))]
    exact le_max_right ..

include hx hy hxy in
lemma gaussian_wedge (b : ℝ) :
    c * (∫ q in ratio x y ⁻¹' Iic b, (⟪x,q⟫)⁺ ∂γ) = fraction b := by
  let s := ratio x y ⁻¹' Iic b
  let v := y + (1-b) • x
  let K (t : ℝ) := ({t • x, v, 0} : Finset Base)
  have ms : MeasurableSet s := ratio_meas x y measurableSet_Iic
  let W (t : ℝ) := (leg (b+t-1) + ‖v‖ + t)/2
  have eq (t : ℝ) (ht : 0 < t) : W t = c * ∫ q, Gaussian.support (K t) q ∂γ := by
    unfold W K
    rw [← Gaussian.width_eq, Gaussian.width_triangle, Gaussian.perim3,
      dist_leg hx hy hxy b t, dist_zero_right, dist_zero_left,
      norm_smul, hx, mul_one, Real.norm_of_nonneg ht.le]
  let a := c * ∫ q in s, (⟪x,q⟫)⁺ ∂γ
  have h (t) (ht : 0 < t) : (t-1) * a ≤ W t - W 1 := by
    unfold a
    rw [mul_left_comm, ← integral_indicator ms, ← integral_const_mul, eq _ ht, eq _ zero_lt_one,
      ← mul_sub, ← integral_sub (Gaussian.integrable _) (Gaussian.integrable _)]
    refine mul_le_mul_of_nonneg_left (integral_mono
      (((Gaussian.integ x).pos_part.indicator ms).const_mul _)
      ((Gaussian.integrable _).sub (Gaussian.integrable _)) ?_) (by positivity)
    intro q
    have expn (u : ℝ) : Gaussian.support (K u) q =
        max (u * ⟪x,q⟫) (max (⟪y,q⟫ + (1-b)*⟪x,q⟫) 0) := by
      unfold K v
      rw [Gaussian.ins (by simp), Gaussian.ins (by simp), Gaussian.support_one, inner_zero_left,
        real_inner_smul_left, inner_add_left, real_inner_smul_left]
    dsimp only
    rw [expn,expn,one_mul]
    simp only [indicator,s,mem_preimage,ratio,mem_Iic]
    exact triangle_subgradient ..
  have low : IsLocalMin (fun t => W t - t * a) 1 := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    linarith [h t ht]
  have dw : HasDerivAt W (fraction b) 1 := by
    have id1 := hasDerivAt_id' (1:ℝ)
    have d := (leg_deriv _).comp 1 ((id1.const_add b).sub_const 1)
    unfold fraction
    rw [add_comm]
    unfold W
    simpa using (((d.add_const ‖v‖).add id1).div_const 2)
  have zero := low.hasDerivAt_eq_zero (dw.sub ((hasDerivAt_id' _).mul_const a))
  change a = fraction b
  linarith

include hx hy hxy in
lemma gaussian_slope {t} (ht : MeasurableSet t) :
    (∫⁻ q in ratio x y ⁻¹' t, ENNReal.ofReal (c * (⟪x,q⟫)⁺) ∂γ) = slope t := by
  let ρ := ratio x y
  let f (q) := c * (⟪x,q⟫)⁺
  let μ := (γ).withDensity (fun q => ENNReal.ofReal (f q))
  have m : Measurable ρ := ratio_meas ..
  have := slope_prob
  have e : slope = μ.map ρ := by
    apply Measure.ext_of_Iic
    intro b
    rw [slope_Iic, Measure.map_apply m measurableSet_Iic, withDensity_apply _ (m measurableSet_Iic)]
    rw [← gaussian_wedge hx hy hxy, ← integral_const_mul]
    exact ofReal_integral_eq_lintegral_ofReal
      (((Gaussian.integ x).pos_part.const_mul c).integrableOn)
      (.of_forall fun _ => mul_nonneg (by positivity) (posPart_nonneg _))
  rw [e, Measure.map_apply m ht, withDensity_apply _ (m ht)]

/-- On each nonzero Gaussian ray the axial coordinate is the involution
`t ↦ c * r / t`. Its Jacobian gives the axial density on the appropriate half-line. -/
lemma fiber {r : ℝ} (hr : r ≠ 0) {s} (hs : MeasurableSet s) :
    homogeneousLaw {a | a*r ∈ s} =
      ENNReal.ofReal (c * r⁺) * dR (s ∩ Ioi 0) +
      ENNReal.ofReal (c * (-r)⁺) * dR (s ∩ Iio 0) := by
  let f (t : ℝ) := c * r / t
  have hc : 0 < c := by positivity
  have hi : Function.Involutive f := fun _ => div_div_cancel₀ (mul_ne_zero hc.ne' hr)
  have hm : Measurable f := by unfold f; fun_prop
  let T := s ∩ f ⁻¹' Ioi 0
  have hT : MeasurableSet T := hs.inter (hm measurableSet_Ioi)
  have e : homogeneousLaw {a | a*r ∈ s} = volume (f '' T) := by
    have m : MeasurableSet {a | a*r ∈ s} := hs.preimage (show Measurable (· * r) by fun_prop)
    rw [homogeneousLaw, Measure.map_apply measurable_scaleInv m,
      Measure.restrict_apply (m.preimage measurable_scaleInv), hi.image_eq_preimage_symm]
    congr 1
    ext t
    change (scaleInv t * r ∈ s ∧ 0 < t) ↔ (f t ∈ s ∧ 0 < f (f t))
    rw [hi t]
    simp only [f, scaleInv, div_mul_eq_mul_div]
  have hd (t) (ht : t ∈ T) : HasDerivWithinAt f (c * r * (-(t ^ 2)⁻¹)) T t := by
    have ht' : t ≠ 0 := fun h => (show 0 < f t from ht.2).ne (by simp [f, h])
    simpa only [f, div_eq_mul_inv] using
      ((hasDerivAt_inv ht').const_mul (c * r)).hasDerivWithinAt (s := T)
  have jac := lintegral_image_eq_lintegral_abs_deriv_mul hT hd hi.injective.injOn (fun _ => 1)
  rw [e]
  trans ENNReal.ofReal (c * |r|) * dR T
  · rw [dR, withDensity_apply _ hT, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simpa only [setLIntegral_one, mul_one, abs_mul, abs_neg, abs_of_pos hc, abs_inv, abs_sq,
      ENNReal.ofReal_mul (mul_nonneg hc.le (abs_nonneg r))] using jac
  rcases hr.lt_or_gt with h | h
  · have hneg : c * r < 0 := mul_neg_of_pos_of_neg hc h
    have sign : f ⁻¹' Ioi 0 = Iio 0 := by
      ext t
      change 0 < c * r / t ↔ t < 0
      simp only [div_pos_iff, hneg, hneg.not_gt, false_and, true_and, false_or]
    simp [T, sign, abs_of_neg h, posPart_eq_zero.mpr h.le,
      posPart_eq_self.mpr (neg_nonneg.mpr h.le)]
  · have sign : f ⁻¹' Ioi 0 = Ioi 0 := Set.ext fun _ => div_pos_iff_of_pos_left (mul_pos hc h)
    simp [T, sign, abs_of_pos h, posPart_eq_self.mpr h.le,
      posPart_eq_zero.mpr (neg_nonpos.mpr h.le)]

lemma ratio_smul (x y) {a : ℝ} (ha : 0 < a) (q) :
    ratio x y (a • q) = ratio x y q := by
  simp only [ratio, real_inner_smul_right, abs_mul, abs_of_pos ha]
  rw [mul_div_mul_left _ _ ha.ne']

include hx hy hxy in
lemma rectangle {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Λ Base {q | (⟪x,q⟫,ratio x y q) ∈ s ×ˢ t} = dR s * slope t := by
  have m : MeasurableSet {q | (⟪x,q⟫,ratio x y q) ∈ s ×ˢ t} :=
    ((show Measurable (fun q => ⟪x,q⟫) by fun_prop).prodMk (ratio_meas x y)) (hs.prod ht)
  have sm : Measurable (fun p : Base × ℝ => p.2 • p.1) := by fun_prop
  rw [Λ_eq_blend, blend, Measure.restrict_apply m,
    Measure.map_apply sm (m.inter (measurableSet_singleton _).compl),
    Measure.prod_apply (sm (m.inter (measurableSet_singleton _).compl))]
  let U := ratio x y ⁻¹' t
  let score (x q : Base) := ENNReal.ofReal (c * (⟪x,q⟫)⁺)
  let f (q) := score x q * dR (s ∩ Ioi 0) + score (-x) q * dR (s ∩ Iio 0)
  have mx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  trans ∫⁻ q, U.indicator f q ∂γ
  · refine lintegral_congr_ae ?_
    filter_upwards [Gaussian.projection_ae mx] with q hq
    have ne : q ≠ 0 := fun h => hq (by simp [h])
    trans homogeneousLaw {a | a * ⟪x,q⟫ ∈ s ∧ ratio x y q ∈ t}
    · apply measure_congr
      filter_upwards [ae_pos_homogeneousLaw] with a ha
      change (((⟪x,a • q⟫ ∈ s ∧ ratio x y (a • q) ∈ t) ∧ a • q ≠ 0) =
        (a * ⟪x,q⟫ ∈ s ∧ ratio x y q ∈ t))
      rw [real_inner_smul_right, ratio_smul x y ha, and_iff_left (smul_ne_zero ha.ne' ne)]
    by_cases h : q ∈ U
    · rw [indicator_of_mem h]
      change ratio x y q ∈ t at h
      simp only [h, and_true, fiber hq hs, f, score, inner_neg_left]
    · rw [indicator_of_notMem h]
      change ratio x y q ∉ t at h
      simp only [h, and_false, ofPred_false, measure_empty]
  have g : (∫⁻ q in U, score x q ∂γ) = slope t :=
    gaussian_slope hx hy hxy ht
  have g' : (∫⁻ q in U, score (-x) q ∂γ) = slope t := by
    have e : ratio (-x) y = ratio x y := by
      funext q
      simp only [ratio, inner_neg_left, abs_neg]
    simpa only [e] using
      gaussian_slope (x := -x) (by rw [norm_neg, hx]) hy (by rw [inner_neg_left, hxy, neg_zero]) ht
  have mU : MeasurableSet U := ratio_meas x y ht
  have ms (z) : Measurable (score z) := by
    exact (measurable_const.mul ((show Measurable (fun q => ⟪z,q⟫) by fun_prop).posPart)).ennreal_ofReal
  have half : dR (s ∩ Iio 0) = dR (s \ Ioi 0) := by
    rw [Set.sdiff_eq, compl_Ioi]
    exact measure_congr (.inter .rfl Iio_ae_eq_Iic)
  rw [lintegral_indicator mU]
  unfold f
  rw [lintegral_add_left ((ms x).mul_const _), lintegral_mul_const _ (ms _),
    lintegral_mul_const _ (ms _), g,g', ← mul_add, half,
    measure_inter_add_sdiff _ measurableSet_Ioi, mul_comm]

end

public theorem density_service : Density where
  slope_prob := slope_prob
  slope_Ioo := slope_short
  mp ι := by
    have m : Measurable (ang ι) :=
      ((show Measurable (fun q => ⟪r ι,q⟫) by fun_prop).prodMk (ratio_meas _ _))
    have := slope_prob
    have : SigmaFinite dR := by unfold dR; infer_instance
    refine ⟨m, (Measure.prod_eq (fun s t hs ht => ?_)).symm⟩
    rw [Measure.map_apply m (hs.prod ht)]
    exact rectangle (norm_r ι) (norm_z ι) (inner_r_z ι) hs ht

end OAI.NumberTheory.BSD.RADCOM.Fan
