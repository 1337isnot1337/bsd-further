/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Basic moment integrals. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta.Moments


open Real Set MeasureTheory

lemma pow (n m : ℕ) :
    Moment n (fun x : ℝ ↦ x^m) (((n:ℝ)+2)*((n:ℝ)+1)/(n+m+1)) where
  cont := by fun_prop
  val := by
    simp [← pow_add, integral_pow, div_eq_mul_inv]

lemma unit (n : ℕ) : Moment n (fun _ ↦ (1 : ℝ)) (n+2) := by
  simpa [mul_div_cancel_right₀ _ (show ((n : ℝ)+1) ≠ 0 by positivity)] using pow n 0

lemma linear (n : ℕ) : Moment n (fun x ↦ (x : ℝ)) (n+1) := by
  simpa using ((pow n 1).reval (b := (n:ℝ)+1) (by push_cast; cash))

lemma line (n : ℕ) : Moment n (fun x ↦ (1-x : ℝ)) 1 :=
  ((unit n).sub (linear n)).reval (by cash)

private lemma integral_power_log (n : ℕ) :
    ∫ x in (0:ℝ)..1, x^n * log x = -1/(n+1 : ℝ)^2 := by
  -- Substituting u = x^(n+1) gives one factor n+1 from log u and one from du.
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (g := log) (f := fun x ↦ x^(n+1))
    (f' := fun x ↦ (n+1 : ℝ) * x^n) (by fun_prop)
    (fun x _ ↦ by simpa using hasDerivAt_pow (n+1) x)
    (fun x hx ↦ mul_nonneg (by positivity) (pow_nonneg (by simpa using hx.1.le) _))
  have factor (x : ℝ) :
      log (x^(n+1)) * ((n+1 : ℝ) * x^n) = (n+1 : ℝ)^2 * (x^n * log x) := by
    rw [log_pow, Nat.cast_add_one]
    ring
  rw [eq_div_iff (by positivity), mul_comm, ← intervalIntegral.integral_const_mul]
  simpa only [Function.comp_apply, factor, zero_pow (Nat.succ_ne_zero _), one_pow,
    integral_log_from_zero, log_one, mul_zero, zero_sub] using h

lemma entropy (n : ℕ) : Moment n (fun x ↦ x * log x) (-((n+1)/(n+2))) where
  cont := ((continuous_id'.pow n).mul continuous_mul_log).continuousOn
  val := by
    simp only [RCLike.ofReal_real_eq_id, id_eq, ← mul_assoc, ← pow_succ]
    rw [integral_power_log]
    push_cast
    cash

lemma poleTerm (n : ℕ) (hn : 0 < n) :
    Moment n (fun x ↦ (1-x)*log x) (-(1/(n+1) + 1/(n+2))) := by
  have hl : Moment n log (-((n + 2) / (n + 1))) := by
    constructor
    · -- For n = m + 1 the weighted logarithm is the m-th entropy integrand.
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa only [RCLike.ofReal_real_eq_id, id_eq, pow_succ, mul_assoc] using (entropy m).cont
    · simp [integral_power_log n]
      cash
  simp only [sub_mul, one_mul]
  exact (hl.sub (entropy n)).reval (by cash)

lemma ramp (n : ℕ) {c : ℝ} (hc : c ∈ I) :
    Moment n (fun x ↦ max (c-x) 0) (c^(n+2)) := by
  refine ⟨by fun_prop, ?_⟩
  -- On [0,c] the weighted ramp is the difference of two monomials.
  have cut (x : ℝ) : x ^ n * max (c - x) 0 =
      {t | t ≤ c}.indicator (fun t ↦ t ^ n * c - t ^ (n + 1)) x := by
    by_cases hx : x ≤ c
    · simp [hx, mul_sub, pow_succ]
    · simp [hx, max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]
  simp only [RCLike.ofReal_real_eq_id, id_eq, cut, intervalIntegral.integral_indicator hc]
  rw [intervalIntegral.integral_sub ((intervalIntegral.intervalIntegrable_pow n).mul_const c)
    (intervalIntegral.intervalIntegrable_pow (n + 1)), intervalIntegral.integral_mul_const,
    integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add_one, pow_succ]
  field_simp
  ring

open Complex in
lemma cpow (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Moment n (fun x ↦ (x:ℂ)^z) (((n:ℂ)+2)*((n:ℂ)+1)/(n+z+1)) where
  cont := ((Complex.continuous_ofReal.pow n).mul
    (continuous_ofReal_cpow_const hz)).continuousOn
  val := by
    -- Combine the powers only in the open interval, where the base is nonzero.
    have h : -1 < ((n : ℂ) + z).re := by
      rw [add_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h' : (n : ℂ) + z + 1 ≠ 0 := by
      apply ne_zero_of_re_pos
      rw [add_re, one_re]
      linarith
    have integral : (∫ x in (0 : ℝ)..1, (x : ℂ) ^ n * (x : ℂ) ^ z) =
        ∫ x in (0 : ℝ)..1, (x : ℂ) ^ ((n : ℂ) + z) := by
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx ↦ ?_
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx.1.ne'), Complex.cpow_natCast]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [integral, integral_cpow (.inl h), ofReal_zero, ofReal_one, zero_cpow h',
      Complex.one_cpow, sub_zero, ← mul_div_assoc, mul_one]

end OAI.NumberTheory.RankCircuits.Zeta.Moments
