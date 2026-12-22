/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.LogDensity
import OAI.NumberTheory.BSD.RADCOM.ST.Vague
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.PNT

noncomputable section
open MeasureTheory Function Filter Topology Set

namespace OAI.NumberTheory.BSD.RADCOM

open Real

/-- Weighted window measure on log frequency. -/
def raw (w : Nat.Primes → ℝ) (n : ℝ) : Measure ℝ :=
  Measure.sum fun p ↦ ENNReal.ofReal (w p) • Measure.dirac (logPrime p - n)

lemma raw_apply (w : Nat.Primes → ℝ) (n : ℝ) {s : Set ℝ} (hb : BddAbove s) :
    raw w n s = ∑ p ∈ logWindow n s, ENNReal.ofReal (w p) := by
  rw [raw, Measure.sum_apply_of_countable, tsum_eq_sum (s := logWindow n s)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp [((mem_logWindow hb).mp hp)]
  · intro p hp
    rw [mem_logWindow hb] at hp
    simp [hp]

private instance (w : Nat.Primes → ℝ) (n : ℝ) : IsFiniteMeasureOnCompacts (raw w n) where
  lt_top_of_isCompact K hK := by
    rw [raw_apply _ _ hK.bddAbove]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

lemma raw_real {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p) (n : ℝ) {s : Set ℝ} (hb : BddAbove s) :
    (raw w n).real s = ∑ p ∈ logWindow n s, w p := by
  rw [Measure.real, raw_apply _ _ hb, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_ofReal (hw p)

def tilt (μ : Measure ℝ) : Measure ℝ := μ.withDensity (fun x ↦ ENNReal.ofReal (exp x))

private instance (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    : IsFiniteMeasureOnCompacts (tilt μ) :=
  VagueTendsto.finite_withDensity continuous_exp (fun _ ↦ (exp_pos _).le)

lemma tilt_raw (w : Nat.Primes → ℝ) (n : ℝ) :
    tilt (raw w n) = raw (fun p ↦ exp (logPrime p - n) * w p) n := by
  simp_rw [tilt, raw, withDensity_sum, withDensity_smul_measure, dirac_withDensity,
    smul_smul, ENNReal.ofReal_mul (exp_pos _).le, mul_comm (ENNReal.ofReal (exp _))]

lemma tilt_volume {a b : ℝ} (hab : a < b) :
    (tilt volume).real (Ioc a b) = exp b - exp a := by
  rw [← integral_exp, intervalIntegral.integral_of_le hab.le, Measure.real, tilt,
    withDensity_apply _ measurableSet_Ioc]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ (exp_pos x).le) continuous_exp.aestronglyMeasurable).symm

lemma integral_tilt (μ : Measure ℝ) (f : ℝ → ℝ) :
    ∫ x, (exp x)⁻¹ * f x ∂tilt μ = ∫ x, f x ∂μ := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul
    continuous_exp.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul,
    mul_inv_cancel_left₀ (exp_pos _).ne']

/-- Sufficient criterion by exponential tilt. -/
public lemma logDensity_of_tilt {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    (h : ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun n ↦ ∑ p ∈ logWindow n (Ioc a b), exp (logPrime p - n) * w p)
        atTop (𝓝 (exp b - exp a))) :
    LogDensity w 1 := by
  have ht : VagueTendsto (fun n ↦ tilt (raw w n)) atTop (tilt volume) := by
    refine VagueTendsto.of_Ioc fun a b hab ↦ ?_
    simpa only [tilt_raw, raw_real (fun _ ↦ mul_nonneg (exp_pos _).le (hw _)) _ bddAbove_Ioc,
      tilt_volume hab] using h hab
  have hv : VagueTendsto (raw w) atTop volume := by
    intro f hc hs
    simpa only [integral_tilt] using
      ht (fun x ↦ (exp x)⁻¹ * f x) ((continuous_exp.inv₀ exp_ne_zero).mul hc) hs.mul_left
  intro s _ hb h0
  simpa only [raw_real hw _ hb.bddAbove, mul_one] using hv.real hb h0

open OAI.NumberTheory.RankCircuits.PNT

/--
The exponential tilt cancels the denominator of `pWeight`. A window then
costs the difference of two cumulative sums, both divided by the same
scale. This works for all primes and for the weights of a Frobenius class.
-/
public lemma logDensity_of_prime_sums {m : Nat.Primes → ℝ} (hm : ∀ p, 0 ≤ m p)
    (h : Tendsto (fun t ↦ (∑ p ∈ primesLE t, m p * logPrime p) / exp t) atTop (𝓝 1)) :
    LogDensity (fun p ↦ m p * pWeight p) 1 := by
  have part (b : ℝ) :
      Tendsto (fun n ↦ (∑ p ∈ primesLE (b + n), m p * logPrime p) / exp n)
        atTop (𝓝 (exp b)) := by
    have ht := h.comp (tendsto_atTop_add_const_left _ b tendsto_id)
    simpa [Function.comp_def, exp_add, mul_div_mul_left, exp_ne_zero, ← mul_div_assoc]
      using ht.const_mul (exp b)
  refine logDensity_of_tilt (fun p ↦ mul_nonneg (hm p) (pWeight_pos p).le) ?_
  intro a b hab
  refine ((part b).sub (part a)).congr fun n ↦ ?_
  have win : logWindow n (Ioc a b) = primesOC (a + n) (b + n) := by
    ext p
    rw [mem_logWindow bddAbove_Ioc, mem_Ioc, mem_primesOC, lt_sub_iff_add_lt, sub_le_iff_le_add,
      logPrime, logp]
  have sub : primesLE (a + n) ⊆ primesLE (b + n) :=
    fun p hp ↦ mem_primesLE.mpr ((mem_primesLE.mp hp).trans (add_le_add_left hab.le n))
  rw [← sub_div, ← Finset.sum_sdiff_eq_sub sub, win, primesOC, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [exp_sub, exp_logPrime, pWeight]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  field_simp

/-- PNT in bounded log windows. -/
public lemma logDensity_pWeight : LogDensity pWeight 1 := by
  have h := OAI.NumberTheory.RankCircuits.Zeta.basic.tendsto_W
  simpa only [one_mul] using
    logDensity_of_prime_sums (m := fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (by simpa only [one_mul, W_eq_sum, logp, logPrime] using h)

end OAI.NumberTheory.BSD.RADCOM
