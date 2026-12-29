/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.GaussLaw

/-!
# Third absolute moment via strikes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G.Third

open AR MeasureTheory Set

-- Use the same two payoffs as in the strike formula for the second moment,
-- weighted by the strike t to give the third moment.
private def ker (x t : ℝ) := 6 * t * (max (x - t) 0 + max (-x - t) 0)

private lemma ker_point (x : ℝ) :
    ENNReal.ofReal (|x| ^ 3) = ∫⁻ t in Ioi 0, ENNReal.ofReal (ker x t) := by
  let g (t : ℝ) := (6 * |x|) * t - 6 * t ^ 2
  have h : ker x =ᵐ[volume.restrict (Ioi 0)] (Ioc 0 |x|).indicator g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [ker, indicator_apply, mem_Ioc, mem_Ioi] at *
    split
    · rw [show max (x - t) 0 + max (-x - t) 0 = |x| - t by grind]
      unfold g
      ring
    · rw [show max (x - t) 0 + max (-x - t) 0 = 0 by grind, mul_zero]
  have hi : IntegrableOn g (Ioc 0 |x|) := Continuous.integrableOn_Ioc (by fun_prop)
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hi.integrable_indicator measurableSet_Ioc).integrableOn.congr h.symm)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      change 0 < t at ht
      unfold ker
      positivity)]
  rw [integral_congr_ae h, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (abs_nonneg x)]
  unfold g
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const_mul, integral_pow]
  congr 1
  ring

/-- Combined strikes for law and reflected law. -/
def both (μ : Measure ℝ) (t : ℝ) : ℝ := strike μ t + strike (μ.map (-·)) t

private lemma formula {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun x => x) μ) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ 3) ∂μ =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (6 * t * both μ t) := by
  simp_rw [ker_point]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (ker p.1 p.2)) := by
    unfold ker; fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have m : Integrable (fun x => ker x t) μ :=
    ((Strike.payoff hμ t).add (Strike.put hμ t)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal m (.of_forall fun x => by unfold ker; positivity),
    both, Strike.strike_map measurable_neg, strike,
    ← integral_add (Strike.payoff hμ t) (Strike.put hμ t), ← integral_const_mul]
  rfl

/-- A finite third absolute moment transfers under domination in
symmetric calls. Use the positive-part representation of `|x|³`. -/
lemma transfer {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x => x) μ)
    (hν : Integrable (fun x => x) ν)
    (kν : Integrable (fun x => |x| ^ 3) ν)
    (h : ∀ t, 0 < t → both μ t ≤ both ν t) :
    Integrable (fun x => |x| ^ 3) μ ∧ (∫ x, |x| ^ 3 ∂μ) ≤ ∫ x, |x| ^ 3 ∂ν := by
  have le : (∫⁻ x, ENNReal.ofReal (|x| ^ 3) ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (|x| ^ 3) ∂ν := by
    rw [formula hμ, formula hν]
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h t ht)
      (mul_nonneg (by norm_num) (le_of_lt ht))))
  have nn {μ : Measure ℝ} : 0 ≤ᵐ[μ] (fun x => |x| ^ 3) :=
    .of_forall fun _ => pow_nonneg (abs_nonneg _) _
  rw [← ofReal_integral_eq_lintegral_ofReal kν nn] at le
  have km : Integrable (fun x => |x| ^ 3) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal nn).mpr (le.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal km nn,
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae nn)] at le
  exact ⟨km, le⟩

end OAI.NumberTheory.HeckeWeil.G.Third
