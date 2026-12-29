/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.MomentOrder
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Gaussian identification under arbitrarily fine root decomposition

If for every positive integer n we can write a probability law of mean
zero and finite variance as convolution of n identical increments
(mean zero, variance divided by n), with increment law dominated
in symmetric calls by a C/√n scale centered Gaussian (fixed C),
it is itself Gaussian.

The third absolute moment bounds the third derivative of the characteristic
function, giving a uniform quadratic Taylor approximation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Third

open Filter Topology MeasureTheory ProbabilityTheory

lemma gauss_third_int (s : ℝ) :
    Integrable (fun x => |x| ^ 3) (gauss s) := by
  have h : MemLp id ↑(3 : ℕ) (gauss s) :=
    memLp_id_gaussianReal' _ (by norm_num)
  exact h.integrable_norm_pow'

lemma gauss_third_scale {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    (∫ x, |x| ^ 3 ∂(gauss (c * s))) = c ^ 3 * ∫ x, |x| ^ 3 ∂(gauss s) := by
  rw [← gauss_scale, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp_rw [abs_mul, abs_of_nonneg hc, mul_pow]

/--
A convolution root via characteristic functions, with symmetric
call domination and variance bookkeeping.
-/
structure Root (ρ : Measure ℝ) (n : ℕ) (σ C : ℝ) where
  /-- Increment law. -/
  μ : Measure ℝ
  [prob : IsProbabilityMeasure μ]
  mean_int : Integrable (fun x => x) μ
  mean : (∫ x, x ∂μ) = 0
  var_int : Integrable (fun x => x ^ 2) μ
  var : n * (∫ x, x ^ 2 ∂μ) = σ ^ 2
  both_le (t) (ht : 0 < t) : both μ t ≤ both (gauss ((√n)⁻¹ * C)) t
  pow (t) : charFun ρ t = charFun μ t ^ n

attribute [instance] Root.prob

variable {ρ : Measure ℝ} {n : ℕ} {σ C : ℝ}

lemma Root.error (g : Root ρ n σ C) (t : ℝ) :
    dist (n * (charFun g.μ t - 1)) (-((σ : ℂ) * t) ^ 2 / 2) ≤
      (4 * |t| ^ 3 * (∫ x, |x| ^ 3 ∂(gauss C))) * (√n)⁻¹ := by
  obtain ⟨i3, b3⟩ := transfer g.mean_int (gauss_int _) (gauss_third_int _) g.both_le
  rw [gauss_third_scale (by positivity)] at b3
  have h3 : MemLp id (↑(3 : ℕ)) g.μ := by
    rw [← integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)]
    simpa using i3
  have hd := contDiff_charFun h3
  let M := ∫ x, |x| ^ 3 ∂g.μ
  -- The oscillatory factor has modulus one, uniformly in the frequency.
  have bound (u : ℝ) : ‖iteratedDeriv 3 (charFun g.μ) u‖ ≤ M := by
    rw [iteratedDeriv_charFun h3, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact norm_integral_le_of_norm_le i3 (.of_forall fun x => by simp [Complex.norm_exp])
  -- Move the center of the quadratic Taylor polynomial from 0 to t.
  let P (u : ℝ) := taylorWithinEval (charFun g.μ) 2 Set.univ u t
  have der (u : ℝ) : HasDerivAt P
      (((2 : ℝ)⁻¹ * (t - u) ^ 2) • iteratedDeriv 3 (charFun g.μ) u) u := by
    have h := hasDerivWithinAt_taylorWithinEval (f := charFun g.μ) (n := 2) (x := t)
      uniqueDiffOn_univ (s' := Set.univ) Filter.univ_mem (Set.mem_univ u) Set.Subset.rfl
      (hd.of_le (by norm_num)).contDiffOn (by
        rw [iteratedDerivWithin_univ]
        exact (hd.differentiable_iteratedDeriv' 2 u).differentiableWithinAt)
    simpa [P, Nat.factorial_two] using h
  have step : ‖P t - P 0‖ ≤ 4 * |t| ^ 2 * M * ‖t - 0‖ := by
    refine (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (der u).hasDerivWithinAt) ?_ Set.left_mem_uIcc Set.right_mem_uIcc
    intro u hu
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
    have lt : |t - u| ≤ |t| := by simpa using Set.abs_sub_right_of_mem_uIcc hu
    exact mul_le_mul (mul_le_mul (by norm_num) (pow_le_pow_left₀ (abs_nonneg _) lt 2)
      (sq_nonneg _) (by norm_num)) (bound u) (norm_nonneg _) (by positivity)
  have pe : (n : ℂ) * (P 0 - 1) = -((σ : ℂ) * t) ^ 2 / 2 := by
    have h := taylorWithinEval_charFun_two_zero (P := g.μ) (X := id) aemeasurable_id
      (by rw [Measure.map_id]; exact h3.mono_exponent (by norm_num)) t
    simp only [Measure.map_id, Pi.pow_apply, id_eq, g.mean, Complex.ofReal_zero, zero_mul,
      add_zero] at h
    rw [show P 0 = _ from h, mul_pow (σ : ℂ),
      ← show ((σ ^ 2 : ℝ) : ℂ) = (σ : ℂ) ^ 2 from Complex.ofReal_pow .., ← g.var]
    push_cast
    ring
  rw [← pe, dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_right, norm_mul, Complex.norm_natCast]
  rw [show P t = _ from taylorWithinEval_self .., sub_zero, Real.norm_eq_abs] at step
  have p : (n : ℝ) * (√n)⁻¹ ^ 3 = (√n)⁻¹ := by
    rcases n.eq_zero_or_pos with h | h
    · simp [h]
    field_simp
    exact (Real.sq_sqrt (by positivity)).symm
  have b : ‖charFun g.μ t - P 0‖ ≤ 4 * |t| ^ 3 * M := step.trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left
    (b.trans (mul_le_mul_of_nonneg_left b3 (by positivity))) (by positivity)).trans_eq ?_
  conv_rhs => rw [← p]
  ring

theorem of_roots [IsFiniteMeasure ρ] (h : ∀ n, 0 < n → Nonempty (Root ρ n σ C)) : ρ = gauss σ := by
  apply Measure.ext_of_charFun
  funext t
  let g (n : ℕ) := if p : 0 < n then charFun (h n p).some.μ t - 1 else 0
  have hg : Tendsto (fun n : ℕ => n * g n) atTop (𝓝 (- ((σ : ℂ) * t) ^ 2 / 2)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have H :=
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul (4 * |t| ^ 3 * (∫ x, |x| ^ 3 ∂(gauss C)))
    rw [mul_zero] at H
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ H
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold g
    rw [dite_eq_left hn]
    exact Root.error ..
  rw [charFun_gauss]
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := charFun ρ t)).congr' ?_)
    (Complex.tendsto_one_add_pow_exp_of_tendsto hg)
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold g
  rw [dite_eq_left hn, add_comm 1, sub_add_cancel]
  exact Root.pow ..

end OAI.NumberTheory.HeckeWeil.G.Third
