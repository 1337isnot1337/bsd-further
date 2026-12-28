/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Momentum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
@[fun_prop]
theorem measurable_slope : Measurable (slope (ι := ι)) := by unfold slope; fun_prop

private theorem lintegral_pos_half {f : ℝ → ℝ≥0∞} (h : ∀ r ≤ 0, f r = 0) :
    ∫⁻ r, f r = ∫⁻ r in Ioi 0, f r := by
  have hs : Function.support f ⊆ Ioi 0 := Function.support_subset_iff'.mpr
    fun r hr => h r (not_lt.mp hr)
  rw [← lintegral_indicator measurableSet_Ioi, indicator_eq_self.mpr hs]

private abbrev split := (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)).symm

/-- Lebesgue measure in height and slope coordinates for functions supported at positive height. -/
private theorem lintegral_height_slope
    {f : Mom ι → ℝ≥0∞} (hf : Measurable f) (h : ∀ p : Mom ι, p none ≤ 0 → f p = 0) :
    ∫⁻ p, f p =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (r ^ Fintype.card ι) * f (r • dir x) := by
  have e : Measure.map split (volume.prod volume) = (volume : Measure (Mom ι)) :=
    Measure.pi_map_piOptionEquivProd (β := fun _ : Option ι => ℝ) (fun _ => volume)
  rw [← e, lintegral_map hf (by fun_prop), lintegral_prod_symm _ (by fun_prop)]
  have vanishes (r : ℝ) (hr : r ≤ 0) : ∫⁻ x, f (split (x, r)) = 0 :=
    (lintegral_congr (fun _ => h _ hr)).trans lintegral_zero
  rw [lintegral_pos_half vanishes]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  have pack (x : Slope ι) : split (r • x, r) = r • dir x := by
    ext (_ | i)
    · change r = r • (1 : ℝ)
      simp
    · rfl
  rw [lintegral_dilate (by fun_prop) hr]
  simp_rw [pack]

/-- The horizontal Jacobian cancels all but two powers of the positive height. -/
private theorem dens_dilate {r : ℝ} (hr : 0 < r) (x : Slope ι) :
    r ^ Fintype.card ι * dens ι (radius (r • dir x)) =
      dens ι (radius (dir x)) * (r ^ 2)⁻¹ := by
  simp [dens, dim, radius_smul, abs_of_pos hr, mul_pow, pow_succ]
  have : 0 < radius (dir x) := zero_lt_one.trans_le (one_le_radius_dir _)
  field_simp

/-- Positive vertical half: momentum is `dr/r²` times angular. -/
theorem lambda_polar {f : Mom ι → ℝ≥0∞} (hf : Measurable f) (h : ∀ p : Mom ι, p none ≤ 0 → f p = 0)
    : ∫⁻ p, f (mom ι p) ∂Λ (Space ι)
      = ∫⁻ r in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal ((r^2)⁻¹) * f (r • dir x) ∂angular ι := by
  rw [lambda_density hf (h 0 le_rfl),
    lintegral_height_slope (by fun_prop) (by
      intro p hp
      rw [h p hp, mul_zero])]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  rw [angular, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), dens_dilate hr,
    ENNReal.ofReal_mul (dens_nonneg _ (radius_nonneg _)), mul_assoc]

/-- Separable vertical and angular. -/
theorem lambda_mul
    {f : ℝ → ℝ≥0∞} {g : Slope ι → ℝ≥0∞}
    (hf : Measurable f) (h : ∀ r ≤ 0, f r = 0) (hg : Measurable g)
    : (∫⁻ p, f (mom ι p none) * g (slope (mom ι p)) ∂Λ (Space ι))
      = (∫⁻ r, ENNReal.ofReal ((r^2)⁻¹) * f r) * ∫⁻ x, g x ∂angular ι := by
  rw [lambda_polar
      (f := fun p => f (p none) * g (slope p))
      (by fun_prop)
      (fun p hp => by rw [h _ hp, zero_mul]),
    lintegral_pos_half (f := fun r => ENNReal.ofReal ((r ^ 2)⁻¹) * f r)
      (fun r hr => by rw [h r hr, mul_zero]),
    ← lintegral_mul_const _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp_rw [slope_smul _ (mem_Ioi.mp hr).ne', slope_dir]
  simp only [Pi.smul_apply, dir_none, smul_eq_mul, mul_one, ← mul_assoc]
  rw [lintegral_const_mul _ hg]

end OAI.NumberTheory.EllipticRank.Wind
