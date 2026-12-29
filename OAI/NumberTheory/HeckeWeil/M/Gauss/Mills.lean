/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! Mills and stop-loss bounds for standard normal. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M.Gauss

open ProbabilityTheory MeasureTheory Real Filter Set

/-- Standard normal density. -/
def dens : ℝ → ℝ := gaussianPDFReal 0 1

/-- Standard normal upper tail probability. -/
def tail (t : ℝ) : ℝ := (gaussianReal 0 1).real (Ici t)

variable (t : ℝ) (n : ℕ)

lemma dens_eq : dens t = (√(2 * π))⁻¹ * exp (-t ^ 2 / 2) := by
  simp [dens, gaussianPDFReal_def]

lemma dens_pos : 0 < dens t := gaussianPDFReal_pos _ _ _ one_ne_zero

lemma dens_deriv : HasDerivAt dens (-t * dens t) t := by
  rw [show dens = _ from funext dens_eq]
  convert! ((((hasDerivAt_id' t).fun_pow 2).neg.div_const 2).exp.const_mul _) using 1
  simp
  ring

/-- Integrate the derivative of a weighted density on the upper tail. -/
private lemma tail_by_parts {f g : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) (hg : Integrable g (gaussianReal 0 1))
    (hd : ∀ x, HasDerivAt (fun y => dens y * f y) (-(dens x * g x)) x) :
    (∫ x in Ici t, g x ∂gaussianReal 0 1) = dens t * f t := by
  have hi {k : ℝ → ℝ} (h : Integrable k (gaussianReal 0 1)) :
      IntegrableOn (fun x => dens x * k x) (Ioi t) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF ..)
        (Eventually.of_forall (fun _ => gaussianPDF_lt_top))] at h
    simp only [toReal_gaussianPDF] at h
    exact h.integrableOn
  have i : IntegrableOn (fun x => -(dens x * g x)) (Ioi t) := (hi hg).neg
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) i
    (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => hd x) i (hi hf))
  rw [integral_neg, zero_sub, neg_inj] at e
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF ..)
      (Eventually.of_forall (fun _ => gaussianPDF_lt_top)) _ measurableSet_Ici,
    integral_Ici_eq_integral_Ioi]
  simp only [toReal_gaussianPDF]
  exact e

private lemma normal_sq : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal' _ (by simp)

/-- Moment of excess over threshold, integrated on upper tail. -/
def excess (t : ℝ) (n : ℕ) := ∫ x in Ici t, (x - t) ^ n ∂gaussianReal 0 1

lemma excess_nonneg : 0 ≤ excess t n :=
  setIntegral_nonneg measurableSet_Ici (fun _ hx => pow_nonneg (sub_nonneg.mpr hx) _)

lemma excess_eq (hn : n ≠ 0) :
    excess t n = ∫ x, (max (x - t) 0) ^ n ∂gaussianReal 0 1 := by
  rw [excess, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : t ≤ x <;> simp [h, hn, le_of_not_ge]

lemma excess_rec0 : excess t 1 + t * tail t = dens t := by
  have hi := (normal_sq.integrable (by norm_num)).sub' (integrable_const t)
  have e := tail_by_parts t (integrable_const 1) (hi.fun_add (integrable_const t))
    (fun x => by simpa [mul_comm] using dens_deriv x)
  rw [integral_add hi.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul] at e
  simpa [excess, tail, mul_comm] using e

variable {t}

lemma tail_upper (ht : 0 < t) : tail t ≤ dens t / t := by
  rw [le_div_iff₀ ht]
  linarith [excess_rec0 t, excess_nonneg t 1]

lemma tail_lower (t : ℝ) : dens t * t / (t ^ 2 + 1) ≤ tail t := by
  rw [div_le_iff₀ (by positivity)]
  -- The negative derivative of (2t - x) times the density is bounded
  -- above by (1 + t²) times the density, with slack (x - t)².
  have hi : Integrable (fun x => (x - t)^2) (gaussianReal 0 1) :=
    (normal_sq.sub (memLp_const t)).integrable_sq
  have e := tail_by_parts t ((integrable_const (2*t)).sub' (normal_sq.integrable (by norm_num)))
    ((integrable_const (t^2 + 1)).sub' hi) (by
      intro x
      convert! (dens_deriv x).mul ((hasDerivAt_id' x).const_sub (2*t)) using 1
      ring)
  rw [integral_sub (integrable_const _) hi.integrableOn, setIntegral_const, smul_eq_mul] at e
  unfold tail
  linarith [setIntegral_nonneg (μ := gaussianReal 0 1) (s := Ici t)
    measurableSet_Ici (fun x _ => sq_nonneg (x - t))]

end OAI.NumberTheory.HeckeWeil.M.Gauss
