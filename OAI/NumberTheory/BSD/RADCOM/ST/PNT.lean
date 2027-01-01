/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.LogDensity
public import OAI.NumberTheory.RankCircuits.Analytic.PNT
import OAI.NumberTheory.BSD.RADCOM.ST.Vague
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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

/-- The primes with logarithm in `(n+a, n+b]` form the log window `(a, b]` centered at `n`. -/
public lemma primesOC_eq_logWindow (n a b : ℝ) :
    primesOC (n+a) (n+b) = logWindow n (Ioc a b) := by
  ext p
  rw [mem_primesOC, mem_logWindow bddAbove_Ioc, mem_Ioc]
  change n+a < logPrime p ∧ logPrime p ≤ n+b ↔ _
  rw [lt_sub_iff_add_lt, sub_le_iff_le_add, add_comm a, add_comm b]

/-- Test the limiting log density against the exponential on an interval. -/
private lemma tendsto_tilt_of_logDensity {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hd : LogDensity w 1) {a b : ℝ} (hab : a < b) :
    Tendsto (fun n ↦ ∑ p ∈ logWindow n (Ioc a b), exp (logPrime p - n) * w p)
      atTop (𝓝 (exp b - exp a)) := by
  have hv : VagueTendsto (raw w) atTop volume := by
    refine VagueTendsto.of_Ioc fun x y _ ↦ ?_
    have h0 : volume (frontier (Ioc x y)) = 0 :=
      LogDensity.null_frontier_interval Ioo_subset_Ioc_self Ioc_subset_Icc_self
    simpa only [raw_real hw _ bddAbove_Ioc, mul_one] using
      hd measurableSet_Ioc (Metric.isBounded_Ioc x y) h0
  have ht : VagueTendsto (fun n ↦ tilt (raw w n)) atTop (tilt volume) :=
    hv.withDensity continuous_exp (fun _ ↦ (exp_pos _).le)
  have h0 : tilt volume (frontier (Ioc a b)) = 0 :=
    withDensity_absolutelyContinuous _ _
      (LogDensity.null_frontier_interval Ioo_subset_Ioc_self Ioc_subset_Icc_self)
  simpa only [tilt_raw, raw_real (fun _ ↦ mul_nonneg (exp_pos _).le (hw _)) _ bddAbove_Ioc,
    tilt_volume hab] using ht.real (Metric.isBounded_Ioc a b) h0

private lemma weighted_window_eq_tilt (m : Nat.Primes → ℝ) (n a b : ℝ) :
    (∑ p ∈ primesOC (n + a) (n + b), m p * logp p) / exp n =
      ∑ p ∈ logWindow n (Ioc a b), exp (logPrime p - n) * (m p * pWeight p) := by
  rw [primesOC_eq_logWindow, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change m p * logPrime p / _ = _
  rw [exp_sub, exp_logPrime, pWeight]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  field_simp

/-- A nonnegative weight has unit log density exactly when its weighted prime
count has the corresponding cumulative limit. No upper bound is needed. -/
public lemma logDensity_iff_cumulative {m : Nat.Primes → ℝ} (hm : ∀ p, 0 ≤ m p) :
    LogDensity (fun p ↦ m p * pWeight p) 1 ↔
      Tendsto (fun t ↦ (∑ p ∈ primesLE t, m p * logp p) / exp t) atTop (𝓝 1) := by
  have hw (p) := mul_nonneg (hm p) (pWeight_pos p).le
  constructor
  · intro hd
    -- The interval (0, 1] alone recovers the cumulative limit.
    apply (weighted_window_iff (fun p ↦ m p * logp p) zero_lt_one).mpr
    simpa only [← weighted_window_eq_tilt, add_zero, exp_zero, one_mul] using
      tendsto_tilt_of_logDensity hw hd zero_lt_one
  intro hc
  refine logDensity_of_tilt hw fun a b hab ↦ ?_
  simpa only [weighted_window_eq_tilt, one_mul] using tendsto_weighted_add_sum hc hab.le

/-- Any one positive window width characterizes density on all bounded continuity sets. -/
public lemma logDensity_iff_window {m : Nat.Primes → ℝ} (hm : ∀ p, 0 ≤ m p) {h : ℝ} (hh : 0 < h) :
    LogDensity (fun p ↦ m p * pWeight p) 1 ↔
      Tendsto (fun t ↦ (∑ p ∈ primesOC t (t + h), m p * logp p) / exp t)
        atTop (𝓝 (exp h - 1)) := by
  rw [logDensity_iff_cumulative hm, weighted_window_iff _ hh, one_mul]

/-- The qualitative PNT is equivalent to unit log density of `log p / p`. -/
public lemma basic_iff_logDensity : Basic ↔ LogDensity pWeight 1 := by
  rw [basic_iff_tendsto_W]
  simpa only [W_eq_sum, one_mul] using
    (logDensity_iff_cumulative (m := fun _ ↦ 1) (fun _ ↦ zero_le_one)).symm

/-- The qualitative PNT gives the density of `log p / p` on bounded log windows. -/
public lemma logDensity_of_pnt (pnt : Basic) : LogDensity pWeight 1 :=
  basic_iff_logDensity.mp pnt

/-- PNT in bounded log windows. -/
public lemma logDensity_pWeight : LogDensity pWeight 1 :=
  logDensity_of_pnt OAI.NumberTheory.RankCircuits.Zeta.basic

end OAI.NumberTheory.BSD.RADCOM
