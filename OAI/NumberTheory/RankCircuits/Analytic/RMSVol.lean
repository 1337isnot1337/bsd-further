/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.RMS
public import OAI.NumberTheory.RankCircuits.Analytic.Shuffle
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volume of RMS-bounded sets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

open Real MeasureTheory

variable {I : Type*} [Fintype I]

/-- Per-coordinate Gaussian log-volume at unit RMS. -/
def gaussianVol := (1 + log (2 * π)) / 2

private theorem log_factorial_upper {n : ℕ} (hn : 0 < n)
    : log n.factorial ≤ n * (log n - 1) + log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul (by positivity) (by positivity)]
    have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / (n + 1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    field_simp at h
    linarith

/-- Integrate over the tail where `x ^ k ≥ k ^ k` to bound the Gamma function below. -/
private theorem log_gamma_lower {k : ℝ} (hk : 0 < k) :
    k * (log k - 1) ≤ log (Gamma (k + 1)) := by
  rw [← Real.log_exp (k * (log k - 1))]
  apply Real.log_le_log (exp_pos _)
  have hg : IntegrableOn (fun x : ℝ ↦ exp (-x) * x ^ k) (Set.Ioi 0) := by
    simpa only [add_sub_cancel_right] using
      Real.GammaIntegral_convergent (show 0 < k + 1 by positivity)
  have hsub : Set.Ioi k ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hk.le
  calc
    _ = ∫ x in Set.Ioi k, exp (-x) * k ^ k := by
      rw [integral_mul_const, integral_exp_neg_Ioi, Real.rpow_def_of_pos hk, ← Real.exp_add]
      congr 1
      ring
    _ ≤ ∫ x in Set.Ioi k, exp (-x) * x ^ k := by
      refine setIntegral_mono_on ((integrableOn_exp_neg_Ioi _).mul_const _) (hg.mono_set hsub)
        measurableSet_Ioi fun x hx ↦ ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk.le hx.le hk.le) (exp_pos _).le
    _ ≤ ∫ x in Set.Ioi 0, exp (-x) * x ^ k := by
      refine setIntegral_mono_set hg ?_ (ae_of_all _ hsub)
      change ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ exp (-x) * x ^ k
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun x hx ↦ mul_nonneg (exp_pos _).le (Real.rpow_nonneg hx.le _)
    _ = Gamma (k + 1) := by
      rw [Real.Gamma_eq_integral (show 0 < k + 1 by positivity), add_sub_cancel_right]

private theorem vol_rms [Nonempty I] {r : ℝ} (hr : 0 < r) :
    let k : ℝ := (Fintype.card I : ℝ) / 2
    volume {x : I → ℝ | RMS x r}
      = ENNReal.ofReal (exp
        (Fintype.card I * (log r + gaussianVol) + (k * (log k - 1) - log (Gamma (k + 1))))) := by
  intro k
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hk : 0 < k := by dsimp [k]; positivity
  have e
      : {x : I → ℝ | RMS x r}
        = WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ I) (√(Fintype.card I) * r) := by
    ext
    simp [RMS.iff_norm hr.le]
  rw [e,
    (PiLp.volume_preserving_toLp I).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    EuclideanSpace.volume_closedBall,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (exp_pos _)
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hr.ne', Real.log_sqrt hcard.le, Real.log_sqrt pi_nonneg]
  have hlog : log (Fintype.card I : ℝ) = log 2 + log k := by
    rw [← Real.log_mul (by norm_num) hk.ne']
    congr 1
    dsimp [k]
    ring
  rw [hlog, gaussianVol, Real.log_mul (by norm_num) pi_ne_zero]
  dsimp [k]
  ring

theorem rms_volume_lower [Nonempty I] {n : ℕ} (hn : Fintype.card I = 2 * n) {r : ℝ} (hr : 0 < r)
    : ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol) - (log n + 1)))
      ≤ volume {x : I → ℝ | RMS x r} := by
  have hk : (Fintype.card I : ℝ) / 2 = n := by rw [hn]; push_cast; ring
  rw [vol_rms hr, hk, Gamma_nat_eq_factorial]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have : 0 < n := by have := Fintype.card_pos (α := I); omega
  linarith [log_factorial_upper this]

theorem rms_volume_upper [Nonempty I] {r : ℝ} (hr : 0 < r)
    : volume {x : I → ℝ | RMS x r}
      ≤ ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol))) := by
  rw [vol_rms hr]
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp]
  exact add_le_of_nonpos_right (sub_nonpos.mpr (log_gamma_lower (by positivity)))

/-- Good block size for RMS volume and pointwise bound. -/
def spanN (g : ℝ) : ℕ := 2 * ⌈(exp g)^2 / 4⌉₊

lemma spanN_pos (g : ℝ) : 0 < spanN g := by unfold spanN; positivity

lemma sqrt_spanN_le {g : ℝ} (hg : 10 ≤ g) : √(spanN g) ≤ exp g := by
  rw [Real.sqrt_le_iff]
  refine ⟨(exp_pos _).le, ?_⟩
  rw [spanN, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [Real.add_one_le_exp g, Nat.ceil_lt_add_one (by positivity : 0 ≤ (exp g)^2 / 4)]

private theorem spanN_vol {g r : ℝ} (hg : 10 ≤ g) (hr : 0 < r)
    : ENNReal.ofReal (exp (spanN g * (log r + gaussianVol - 4 * exp (-g))))
      ≤ volume {x : Fin (spanN g) → ℝ | RMS x r} := by
  let n := ⌈(exp g)^2 / 4⌉₊
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have : NeZero (spanN g) := ⟨(spanN_pos _).ne'⟩
  refine le_trans ?_ (rms_volume_lower (n := n) (Fintype.card_fin (spanN g)) hr)
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp, mul_sub, Fintype.card_fin]
  refine sub_le_sub_left ?_ _
  have hi := sqrt_spanN_le hg
  rw [Real.sqrt_le_iff, spanN, Nat.cast_mul, Nat.cast_ofNat] at hi
  have hl := Real.log_le_log hn (show (n : ℝ) ≤ (exp g) ^ 2 by linarith [hi.2])
  rw [Real.log_pow, Real.log_exp, Nat.cast_ofNat] at hl
  calc
    _ ≤ 2 * exp g := by linarith [Real.add_one_le_exp g]
    _ = (2 * ((exp g) ^ 2 / 4)) * (4 * exp (-g)) := by rw [Real.exp_neg]; field_simp
    _ ≤ _ := by
      rw [spanN, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact Nat.le_ceil _

theorem clipped_vol {g r : ℝ} (hg : 10 ≤ g) (hr : 0 < r) (hdvd : spanN g ∣ Fintype.card I)
    : ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol - 4 * exp (-g))))
      ≤ volume {x : I → ℝ | RMS x r ∧ ∀ i, |x i| ≤ r * exp g} := by
  obtain ⟨m, hm⟩ := hdvd
  rw [mul_comm] at hm
  let e : Fin m × Fin (spanN g) ≃ I := Fintype.equivOfCardEq (by simp [hm])
  let s := Set.univ.pi fun _ : Fin m ↦ {x : Fin (spanN g) → ℝ | RMS x r}
  refine le_trans (b := volume s) ?_ ?_
  · rw [hm, Nat.cast_mul, mul_assoc, Real.exp_nat_mul, ENNReal.ofReal_pow (by positivity),
      volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ bot_le (spanN_vol hg hr) _
  · rw [← vol_curry e]
    refine measure_mono fun x hx ↦ ?_
    have hrms (i) : RMS (fun j ↦ x (e (i, j))) r := hx i trivial
    have h : RMS (fun ij ↦ x (e ij)) r := RMS.prod hr.le hrms
    refine ⟨by simpa using h.equiv e.symm, ?_⟩
    rintro k
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
    refine ((hrms i).pointwise j).trans ?_
    rw [Fintype.card_fin, mul_comm r]
    gcongr
    exact sqrt_spanN_le hg

end OAI.NumberTheory.RankCircuits.HR
