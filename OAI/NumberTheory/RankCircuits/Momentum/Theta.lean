/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Momentum.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Monotone.Union

/-!
# Defect CDF from Jacobi theta sums

A consequence of both expansions: the difference between homogeneous
radial tails and radial tails of momentum (at unit temperature) is the
tail of a *probability* measure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace Theta

def c (n : ℕ) : ℝ := π * ((n : ℝ) + 1) ^ 2
def f (x : ℝ) (n : ℕ) : ℝ := exp (-(c n * x ^ 2))
def T (x : ℝ) : ℝ := ∑' n, f x n
def D (x : ℝ) : ℝ := x⁻¹ - 2 * T x

variable {x : ℝ}

lemma three_le_c (n : ℕ) : 3 ≤ c n := by
  unfold c
  exact (pi_gt_three.le.trans <| le_mul_of_one_le_right pi_pos.le
    (one_le_pow₀ (by simp)))

lemma f_nonneg (x : ℝ) (n) : 0 ≤ f x n := (exp_pos _).le

lemma T_nonneg (x : ℝ) : 0 ≤ T x := tsum_nonneg (f_nonneg x)

lemma sum_f (hx : 0 < x) : HasSum (f x) (T x) := by
  have hn (n : ℕ) : (n : ℝ) ≤ c n := by
    calc
      (n : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by nlinarith
      _ ≤ c n := le_mul_of_one_le_left (sq_nonneg _) (by linarith [pi_gt_three])
  have h := summable_exp_nat_mul_of_ge (neg_neg_of_pos (sq_pos_of_pos hx)) hn
  suffices Summable (f x) from this.hasSum
  unfold f
  simpa only [neg_mul, mul_comm (x ^ 2)] using h

lemma T_cont (hx : 0 < x) : ContinuousAt T x := by
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  refine ContinuousOn.continuousAt (continuousOn_tsum (f := fun n x => f x n)
    (by intro n; unfold f; fun_prop) (sum_f hy).summable ?_) (Ici_mem_nhds hyx)
  intro n z hyz
  rw [Real.norm_of_nonneg (f_nonneg ..), f, f, exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hyz _) (by linarith [three_le_c n])

lemma D_cont (hx : 0 < x) : ContinuousAt D x :=
  (continuousAt_id.inv₀ hx.ne').sub (continuousAt_const.mul (T_cont hx))

private lemma sum_ℤ (hx : 0 < x) :
    ∑' n : ℤ, exp (-π * x^2 * (n:ℝ)^2) = 1 + 2 * T x := by
  rw [two_mul, ← add_assoc]
  have h := sum_f hx
  unfold f c at h
  refine (HasSum.of_nat_of_neg_add_one ?_ ?_).tsum_eq
  · apply (hasSum_nat_add_iff' 1).mp
    simpa [mul_right_comm] using h
  · push_cast
    simpa only [neg_sq, neg_mul, mul_right_comm] using h

lemma D_dual (hx : 0 < x) : D x = 1 - 2 * x⁻¹ * T x⁻¹ := by
  have h := tsum_exp_neg_mul_int_sq (show 0 < x^2 by positivity)
  rw [← sqrt_eq_rpow, sqrt_sq hx.le, show -π / x^2 = -π * x⁻¹^2 by ring,
    sum_ℤ hx, sum_ℤ (by positivity), one_div] at h
  unfold D
  linear_combination -h

/-- Exchanging the two theta expansions rescales the defect by the reciprocal radius. -/
lemma D_inv (hx : 0 < x) : D x = x⁻¹ * D x⁻¹ := by
  rw [D_dual hx, D, inv_inv, mul_sub, inv_mul_cancel₀ hx.ne', mul_assoc, mul_left_comm]

private lemma deriv_f (x : ℝ) (n) : HasDerivAt (fun t => f t n) (-(2*c n*x*f x n)) x := by
  unfold f
  convert! (((hasDerivAt_pow 2 x).const_mul (c n)).neg.exp) using 1
  push_cast; simp only [Pi.neg_apply]; ring

-- The linear weight controls the dual expansion. The cubic weight controls
-- secant slopes in the reciprocal radius.
private lemma anti_weighted_f (n k : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hk : (k : ℝ) + 1 ≤ 2 * 3 * a ^ 2) :
    AntitoneOn (fun x => x ^ (k + 1) * f x n) (Ici a) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · unfold f
    fun_prop
  · unfold f
    fun_prop
  intro x hx
  have hax : a ≤ x := interior_subset hx
  have hc := three_le_c n
  have h : (k : ℝ) + 1 ≤ 2 * c n * x ^ 2 := by
    refine hk.trans ?_
    gcongr
  rw [((hasDerivAt_pow (k + 1) x).fun_mul (deriv_f x n)).deriv,
    Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
  have hw := mul_nonneg (pow_nonneg (ha.trans hax) k) (f_nonneg x n)
  linarith only [mul_le_mul_of_nonneg_right h hw]

private lemma anti_dual (n) : AntitoneOn (fun x => x * f x n) (Ici (1 / 2)) := by
  simpa using anti_weighted_f n 0 (a := 1 / 2) (by norm_num) (by norm_num)

private lemma anti_scaled_T : AntitoneOn (fun x => x * T x) (Ici (1 / 2)) := by
  intro x hx y hy h
  have xp : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx
  exact hasSum_le (fun n => anti_dual n hx hy h)
    ((sum_f (xp.trans_le h)).mul_left y) ((sum_f xp).mul_left x)

private lemma D_small : AntitoneOn D (Ioc 0 2) := by
  intro x hx y hy h
  rw [D_dual hx.1, D_dual hy.1, mul_assoc, mul_assoc]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine anti_scaled_T ?_ ?_ (inv_anti₀ hx.1 h)
  · rw [mem_Ici, one_div]
    exact inv_anti₀ hy.1 hy.2
  · rw [mem_Ici, one_div]
    exact inv_anti₀ hx.1 hx.2

-- The secant between radii 1 and 2 bounds both the later slopes and the tail.
private lemma T_one_sub_two : T 1 - T 2 ≤ 1 / 4 := by
  have h : D 2 ≤ D 1 := D_small ⟨zero_lt_one, one_le_two⟩ ⟨zero_lt_two, le_rfl⟩ one_le_two
  rw [D, D, inv_one, ← one_div] at h
  linarith

-- In the reciprocal coordinate the derivative of a Gaussian is
-- 2 * c n * x ^ 3 * f x n. It decreases with the radius x on [1, ∞).
private lemma anti_cubic (n) : AntitoneOn (fun x => x ^ 3 * f x n) (Ici 1) :=
  anti_weighted_f n 2 zero_le_one (by norm_num)

private lemma reciprocal_slope {a b : ℝ} (ha : 0 < a) (hab : a < b) (n) :
    ∃ r ∈ Ioo a b, (f a n - f b n) / (a⁻¹ - b⁻¹) = 2 * c n * (r ^ 3 * f r n) := by
  obtain ⟨r, hr, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun x => f x n) _ hab (fun x _ => (deriv_f x n).continuousAt.continuousWithinAt)
    (fun x _ => deriv_f x n)
    (fun x => x⁻¹) _ (continuousOn_id.inv₀ fun x hx => (ha.trans_le hx.1).ne')
    (fun x hx => hasDerivAt_inv (ha.trans hx.1).ne')
  refine ⟨r, hr, ?_⟩
  rw [div_eq_iff (sub_pos.mpr (inv_strictAnti₀ ha hab)).ne']
  have hr0 := ha.trans hr.1
  have hb := ha.trans hab
  field_simp at h
  field_simp
  linarith only [h]

-- Compare each secant in reciprocal radius with the one between radii 1 and 2.
-- After summation the needed bound on that secant is exactly D_small.
private lemma D_large : AntitoneOn D (Ici 2) := by
  intro x hx y _ h
  obtain rfl | h := h.eq_or_lt
  · exact le_rfl
  have xp := zero_lt_two.trans_le (mem_Ici.mp hx)
  have slopes : (T x - T y) / (x⁻¹ - y⁻¹) ≤ (T 1 - T 2) / (1⁻¹ - 2⁻¹) := by
    refine hasSum_le ?_ (((sum_f xp).sub (sum_f (xp.trans h))).div_const _)
      (((sum_f zero_lt_one).sub (sum_f zero_lt_two)).div_const _)
    intro n
    obtain ⟨r, hr, er⟩ := reciprocal_slope xp h n
    obtain ⟨s, hs, es⟩ := reciprocal_slope zero_lt_one one_lt_two n
    rw [er, es]
    have hsr := hs.2.le.trans ((mem_Ici.mp hx).trans hr.1.le)
    exact mul_le_mul_of_nonneg_left (anti_cubic n hs.1.le (hs.1.le.trans hsr) hsr)
      (by bound [three_le_c n])
  have hbound : (T 1 - T 2) / (1⁻¹ - 2⁻¹) ≤ 1 / 2 := by
    norm_num
    linarith [T_one_sub_two]
  unfold D
  linarith only [(div_le_iff₀ (sub_pos.mpr (inv_strictAnti₀ xp h))).mp (slopes.trans hbound)]

lemma D_anti : AntitoneOn D (Ioi 0) := by
  have h := D_small.union_right D_large (isGreatest_Ioc zero_lt_two) isLeast_Ici
  exact h.mono Ioi_subset_Ioc_union_Ici

-- Both comparisons apply at radii one and two.
private lemma T_one_le : 2 * T 1 ≤ 1 := by
  have hT : 2 * T 2 ≤ 1 * T 1 :=
    anti_scaled_T (by norm_num [mem_Ici]) (by norm_num [mem_Ici]) one_le_two
  linarith [T_one_sub_two]

lemma T_large (hx : 2 ≤ x) : 2 * x * T x ≤ exp (-x) := by
  have xp : 0 < x := zero_lt_two.trans_le hx
  calc
    2 * x * T x ≤ exp (-x) * T 1 := by
      refine hasSum_le ?_ ((sum_f xp).mul_left _) ((sum_f zero_lt_one).mul_left _)
      intro n
      apply le_trans (mul_le_mul_of_nonneg_right two_mul_le_exp (f_nonneg x n))
      rw [f, f, ← exp_add, ← exp_add, exp_le_exp, one_pow, mul_one]
      have h : 2 * x ≤ c n * (x ^ 2 - 1) := by
        have hc : 2 ≤ c n := by linarith [three_le_c n]
        have hsq : x ≤ x ^ 2 - 1 := by nlinarith
        gcongr
      linarith only [h]
    _ ≤ exp (-x) := mul_le_of_le_one_right (exp_pos _).le (by linarith [T_one_le])

lemma D_le_one (hx : 0 < x) : D x ≤ 1 := by
  rw [D_dual hx]
  exact sub_le_self _ (mul_nonneg (by positivity) (T_nonneg _))

lemma D_error (hx : 0 < x) (hx2 : 2 ≤ x⁻¹) :
    1 - D x ≤ exp (-x⁻¹) := by
  rw [D_dual hx, sub_sub_cancel]
  exact T_large hx2

lemma D_atZero : Tendsto D (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => exp (-x⁻¹)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_inv_nhdsGT_zero
  have h' := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,
      tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (2:ℝ))]
      with x hx hx2 using sub_le_comm.mp (D_error hx hx2)
  · filter_upwards [self_mem_nhdsWithin] with x hx using D_le_one hx

lemma D_atTop : Tendsto D atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.mul (D_atZero.comp tendsto_inv_atTop_nhdsGT_zero)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx using (D_inv hx).symm

end Theta
end OAI.NumberTheory.RankCircuits.Momentum
