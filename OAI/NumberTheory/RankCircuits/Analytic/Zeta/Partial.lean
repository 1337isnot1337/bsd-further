/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Peel

/-! Hadamard log derivative identity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Complex Metric Filter Set
open scoped Topology

open OAI.NumberTheory.HeckeWeil.E1

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

def Spectrum.fraction (w : Spectrum K) (s : ℂ) := (1 / (s - w.z) - 1 / (1 - s - w.z)) / 2

variable (K)

lemma pitch_symm (s : ℂ) : logDeriv (xi K) (1-s) = -logDeriv (xi K) s := by
  have h := (xi_entire K (1-s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)
  simp only [Function.comp_def, xi_symm] at h
  rw [logDeriv_apply, logDeriv_apply, h.deriv, xi_symm]
  ring

lemma xi_smallGrowth (a : ℂ) (ha : ‖a‖ ≤ 1) : SmallGrowth (fun z ↦ xi K (z+a)) := by
  obtain ⟨C, _, h⟩ := growth K
  intro ε he
  have ht : Tendsto (fun j : ℕ ↦ C * ((j + 1 : ℝ) / 2 ^ j)) atTop (𝓝 0) := by
    have hs := summable_choose_mul_geometric_of_norm_lt_one 1
      (by norm_num [Real.norm_eq_abs] : ‖(2 : ℝ)⁻¹‖ < 1)
    simpa [div_eq_mul_inv] using hs.tendsto_atTop_zero.const_mul C
  -- The excess over a quadratic bound is nonpositive on all large shells.
  -- One constant absorbs the finitely many remaining shells.
  have excess : IsBoundedUnder (· ≤ ·) atTop
      (fun j : ℕ ↦ C * bill j - ε / 2 * (2 ^ j) ^ 2) := by
    refine isBoundedUnder_of_eventually_le (a := 0) ?_
    filter_upwards [ht.eventually (ge_mem_nhds (half_pos he))] with j hj
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hj
    rw [sub_nonpos, bill, ← mul_assoc, sq, ← mul_assoc (ε / 2)]
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  obtain ⟨A, hA⟩ := excess.bddAbove_range
  refine ⟨A + ε, fun z ↦ ?_⟩
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near
    (le_add_of_nonneg_right (norm_nonneg z) : 1 ≤ 1 + ‖z‖) (by norm_num : (1 : ℝ) < 2)
  have hz : ‖z + a‖ ≤ 4 * (2 : ℝ) ^ j := by
    rw [pow_succ] at hi
    linarith [norm_add_le z a, norm_nonneg z]
  refine (h j _ hz).trans (Real.exp_le_exp.mpr ?_)
  have hs : ((2 : ℝ) ^ j) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by
    refine (pow_le_pow_left₀ (by positivity) lo 2).trans ?_
    nlinarith [sq_nonneg (1 - ‖z‖)]
  have bound : C * bill j - ε / 2 * (2 ^ j) ^ 2 ≤ A := hA (mem_range_self j)
  linarith [mul_le_mul_of_nonneg_left hs he.le]

private lemma xi_approx {s : ℂ} (hs : xi K s ≠ 0) :
    Tendsto (fun j ↦ ∑ w ∈ packet K j, ((0 - w.z)⁻¹ - (s - w.z)⁻¹))
      atTop (𝓝 (logDeriv (xi K) 0 - logDeriv (xi K) s)) := by
  have hg : SmallGrowth (xi K) := by simpa only [add_zero] using xi_smallGrowth K 0 (by simp)
  have h := (xi_whole K).approx hg (xi_zero_ne K) hs
  have t : Tendsto (fun j : ℕ ↦ (2:ℝ)^j / 4) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_div_const (by norm_num)
  simpa only [Function.comp_def, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
    packet, Spectrum.z] using h.comp t

lemma partial_limit {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun j ↦ ∑ w ∈ packet K j, w.fraction s) atTop (𝓝 (formGrad K s)) := by
  have jet := xi_jet K hs
  have h := ((xi_approx K ((xi_symm K s).trans_ne jet.nz)).sub (xi_approx K jet.nz)).div_const 2
  rw [sub_sub_sub_cancel_left, pitch_symm, jet.logDeriv_eq, sub_neg_eq_add, add_self_div_two] at h
  refine h.congr fun j ↦ ?_
  simp only [Spectrum.fraction, ← Finset.sum_div, Finset.sum_sub_distrib,
    sub_sub_sub_cancel_left, one_div]

end OAI.NumberTheory.RankCircuits.Zeta
