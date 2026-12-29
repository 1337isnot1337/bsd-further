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

private lemma continuous_power_log (n : ℕ) (hn : 0 < n) :
    Continuous (fun x : ℝ ↦ x^n * log x) := by
  cases n with
  | zero => cases hn
  | succ n =>
    simp only [pow_succ, mul_assoc]
    exact (continuous_id'.pow n).mul continuous_mul_log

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
  have hl : Moment n log (-((n+2)/(n+1))) :=
    ⟨(continuous_power_log n hn).continuousOn, by
      simp [integral_power_log n]
      cash⟩
  simp only [sub_mul, one_mul]
  exact (hl.sub (entropy n)).reval (by cash)

lemma ramp (n : ℕ) {c : ℝ} (hc : c ∈ I) :
    Moment n (fun x ↦ max (c-x) 0) (c^(n+2)) := by
  refine ⟨by fun_prop, ?_⟩
  -- Restrict to [0,c] and scale the unit ramp by x = c*t.
  have cut (x : ℝ) : x^n * max (c-x) 0 =
      {t | t ≤ c}.indicator (fun t ↦ t^n * (c-t)) x := by
    by_cases hx : x ≤ c
    · simp [hx, max_eq_left (sub_nonneg.mpr hx)]
    · simp [hx, max_eq_right (sub_nonpos.mpr (le_of_not_ge hx))]
  have scale := intervalIntegral.mul_integral_comp_mul_left
    (a := 0) (b := 1) (f := fun x ↦ x^n * (c-x)) c
  rw [mul_zero, mul_one] at scale
  have factor (t : ℝ) : (c*t)^n * (c-c*t) = c^(n+1) * (t^n * (1-t)) := by
    rw [mul_pow, pow_succ]
    ring
  simp only [RCLike.ofReal_real_eq_id, id_eq, cut, intervalIntegral.integral_indicator hc]
  rw [← scale]
  simp_rw [factor, intervalIntegral.integral_const_mul]
  have h := (line n).val
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h
  calc
    _ = c^(n+2) * (((n+2 : ℝ)*(n+1)) * ∫ t in (0:ℝ)..1, t^n * (1-t)) := by ring
    _ = c^(n+2) := by rw [h, mul_one]

open Complex in
lemma cpow (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Moment n (fun x ↦ (x:ℂ)^z) (((n:ℂ)+2)*((n:ℂ)+1)/(n+z+1)) := by
  have hn : 0 < ((n:ℂ)+z).re := by simp; cash
  have he (x : ℝ) : (x:ℂ)^n * (x:ℂ)^z = (x:ℂ)^((n:ℂ)+z) := by
    by_cases hx : x = 0
    · simp only [hx, ofReal_zero, zero_cpow (show z ≠ 0 from fun e ↦ by simp [e] at hz),
        zero_cpow (show (n:ℂ)+z ≠ 0 from fun e ↦ by simp [e] at hn), mul_zero]
    rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx), Complex.cpow_natCast]
  have hn' : (n:ℂ)+z+1 ≠ 0 := by intro e; rw [eq_neg_of_add_eq_zero_left e, neg_re, one_re] at hn; cash
  constructor <;> simp only [RCLike.ofReal_eq_complex_ofReal, he]
  · exact (continuous_ofReal_cpow_const hn).continuousOn
  · rw [integral_cpow (.inl (by cash))]
    rw [ofReal_zero, ofReal_one, zero_cpow hn', Complex.one_cpow, sub_zero, ← mul_div_assoc,
      mul_one]

end OAI.NumberTheory.RankCircuits.Zeta.Moments
