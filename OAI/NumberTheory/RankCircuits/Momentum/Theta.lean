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

private lemma anti_dual (n) : AntitoneOn (fun x => x * f x n) (Ici (1/2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (by unfold f; fun_prop) (by unfold f; fun_prop)
  intro x hx
  rw [((hasDerivAt_id' x).fun_mul (deriv_f x n)).deriv]
  have hx2 : 1/2 ≤ x := interior_subset hx
  have hc := three_le_c n
  have h : 1 ≤ 2*c n*x^2 := by
    calc (1:ℝ) ≤ 2*3*(1/2)^2 := by norm_num
      _ ≤ _ := by gcongr
  linarith only [le_mul_of_one_le_left (f_nonneg x n) h]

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

-- Both comparisons apply at radii one and two.
private lemma T_one_le : 2 * T 1 ≤ 1 := by
  have hD : D 2 ≤ D 1 := D_small ⟨zero_lt_one, one_le_two⟩ ⟨zero_lt_two, le_rfl⟩ one_le_two
  have hT : 2 * T 2 ≤ 1 * T 1 :=
    anti_scaled_T (by norm_num [mem_Ici]) (by norm_num [mem_Ici]) one_le_two
  rw [D, D, inv_one, ← one_div] at hD
  linarith

-- Compare the Gaussian derivative with the same Gaussian at radius one.
-- The factor exp (-x) also gives the tail estimate below.
private lemma f_large (hx : 2 ≤ x) (n) :
    2 * x * (c n * x ^ 2) * f x n ≤ exp (-x) * f 1 n := by
  set A := c n * x ^ 2
  have hc := three_le_c n
  have h₁ : 4 * c n ≤ A := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (show 4 ≤ x ^ 2 by nlinarith) (by linarith)
  have h₂ : 6 * x ≤ A := by
    calc
      6 * x ≤ 3 * x ^ 2 := by nlinarith
      _ ≤ A := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hA : A ≤ exp (A / 3) := by
    have h : 12 ≤ A := by linarith
    linarith [quadratic_le_exp_of_nonneg (show 0 ≤ A / 3 by linarith), sq_nonneg (A - 12)]
  calc
    2 * x * A * f x n ≤ exp x * exp (A / 3) * f x n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul two_mul_le_exp hA (by linarith) (exp_pos x).le) (f_nonneg x n)
    _ ≤ exp (-x) * f 1 n := by
      rw [f, f, one_pow, mul_one, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      change x + A / 3 + -A ≤ -x + -c n
      linarith only [hc, h₁, h₂]

-- Each f 1 n supplies a share of the reciprocal term for x ≥ 2.
private lemma anti_share (n) :
    AntitoneOn (fun x => x⁻¹ * f 1 n - f x n) (Ici 2) := by
  have d (x : ℝ) (hx : x ∈ Ici 2) :=
    ((hasDerivAt_inv (zero_lt_two.trans_le (mem_Ici.mp hx)).ne').mul_const (f 1 n)).fun_sub
      (deriv_f x n)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt) ?_
  intro x hx
  have hx2 : 2 ≤ x := interior_subset hx
  have xp := zero_lt_two.trans_le hx2
  have h := (f_large hx2 n).trans (mul_le_of_le_one_left
    (f_nonneg 1 n) (exp_le_one_iff.mpr (neg_nonpos.mpr xp.le)))
  field_simp
  linarith only [h]

private lemma D_large : AntitoneOn D (Ici 2) := by
  have sum {x} (hx : x ∈ Ici 2) :
      HasSum (fun n => x⁻¹ * f 1 n - f x n) (x⁻¹ * T 1 - T x) :=
    ((sum_f zero_lt_one).mul_left x⁻¹).sub (sum_f (zero_lt_two.trans_le (mem_Ici.mp hx)))
  intro x hx y hy h
  have shares := hasSum_le (fun n => anti_share n hx hy h) (sum hy) (sum hx)
  -- The remaining coefficient of the reciprocal is nonnegative.
  have rest := mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_two.trans_le (mem_Ici.mp hx)) h)
    (sub_nonneg.mpr T_one_le)
  unfold D
  linarith only [shares, rest]

lemma D_anti : AntitoneOn D (Ioi 0) := by
  have h := D_small.union_right D_large (isGreatest_Ioc zero_lt_two) isLeast_Ici
  exact h.mono Ioi_subset_Ioc_union_Ici

lemma T_large (hx : 2 ≤ x) : 2 * x * T x ≤ exp (-x) := by
  have xp : 0 < x := zero_lt_two.trans_le hx
  calc
    2 * x * T x ≤ exp (-x) * T 1 := by
      refine hasSum_le ?_ ((sum_f xp).mul_left _) ((sum_f zero_lt_one).mul_left _)
      intro n
      have h : 1 ≤ c n * x ^ 2 := by bound [three_le_c n]
      apply le_trans _ (f_large hx n)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h) (f_nonneg x n)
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
