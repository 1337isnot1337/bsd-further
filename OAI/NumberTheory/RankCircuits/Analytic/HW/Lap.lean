/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Laplace
import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Formula

public import OAI.NumberTheory.RankCircuits.Analytic.DirSeries
public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window MeasureTheory Set Filter
open scoped Topology

def test (f : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ := Complex.exp (-s*x) * f x

def xlap (f : ℝ → ℝ) (s : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), test f s x

lemma xlap_real (f : ℝ → ℝ) (s : ℝ) : xlap f s = lap f s := by
  unfold xlap test lap
  rw [← integral_complex_ofReal]
  simp

lemma test_cont {f : ℝ → ℝ} (hf : Continuous f) (s : ℂ) : Continuous (test f s) := by
  unfold test; fun_prop

lemma test_norm (f : ℝ → ℝ) (s : ℂ) (x : ℝ) :
    ‖test f s x‖ = Real.exp (-s.re*x) * |f x| := by simp [test, Complex.norm_exp]


variable {f : ℝ → ℝ} {s : ℂ}

lemma test_integrable (hf : Continuous f) (hg : boundedKernel f) (hs : 0 < s.re) :
    IntegrableOn (test f s) (Ioi (0 : ℝ)) := by
  obtain ⟨C,_,hC⟩ := hg
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mul_const C).mono'
    (test_cont hf s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [test_norm]
  exact mul_le_mul_of_nonneg_left (hC x (le_of_lt hx)) (Real.exp_pos _).le

open OAI.NumberTheory.BSD.RADCOM.C09.Energy (Lap) in
lemma xlap_diff (hf : Continuous f) (hg : boundedKernel f) (hs : 0 < s.re) :
    DifferentiableAt ℂ (xlap f) s := by
  obtain ⟨a, ha, ha'⟩ := exists_between hs
  obtain ⟨C,hC,h⟩ := hg
  let g := fun x => -x * f x
  have hc : Continuous g := continuous_id.neg.mul hf
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := test f) ((DirSeries.half_open a).mem_nhds ha')
    (.of_forall fun _ => (test_cont hf _).aestronglyMeasurable)
    (test_integrable hf ⟨C,hC,h⟩ hs) (F' := test g) (test_cont hc _).aestronglyMeasurable ?_
    ((Lap.linear ha).int.mul_const C) ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    have hx' : 0 ≤ x := le_of_lt hx
    rw [test_norm, show g x = -x * f x from rfl, abs_mul, abs_neg, abs_of_nonneg hx',
      ← mul_assoc, mul_comm (Real.exp _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hz)) hx')) hx') (h _ hx')
        (abs_nonneg _) (by positivity)
  · refine .of_forall fun x z _ => ?_
    unfold test
    refine (((hasDerivAt_id' z).neg.mul_const _).cexp.mul_const _).congr_deriv ?_
    simp [g]; ring


def boxR (a : ℝ) : ℝ := ∫ x in (0 : ℝ)..width, Real.exp (a*x)
def boxC (s : ℂ) : ℂ := ∫ x in (0 : ℝ)..width, Complex.exp (s*x)
def momentR (a : ℝ) := boxR a * boxR (-a)
def moment (s : ℂ) := boxC s * boxC (-s)

lemma tentMoment_eq : tentMoment = momentR (1/2) := by
  simp [tentMoment, momentR, boxR, intervalIntegral.integral_of_le width_pos.le,
    div_eq_mul_inv, mul_comm]

lemma moment_real (a : ℝ) : moment a = momentR a := by
  unfold moment momentR boxC boxR
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_ofReal]
  simp

lemma momentR_zero : momentR 0 = width^2 := by simp [momentR, boxR, sq]

lemma momentR_cont : Continuous momentR := by
  have : Continuous boxR :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry; fun_prop) _ _
  exact this.mul (this.comp continuous_id.neg)

lemma moment_cont : Continuous moment := by
  have : Continuous boxC :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by unfold Function.uncurry; fun_prop) _ _
  exact this.mul (this.comp continuous_id.neg)

lemma boxC_eq (hs : s ≠ 0) : boxC s = (Complex.exp (s*width) - 1) / s := by
  simp [boxC, integral_exp_mul_complex hs]


lemma boxC_regular (hs : s.re ≠ 0) : boxC s ≠ 0 ∧ DifferentiableAt ℂ boxC s := by
  have hne : s ≠ 0 := by contrapose! hs; simp [hs]
  constructor
  · rw [boxC_eq hne]
    refine div_ne_zero (sub_ne_zero.mpr (fun e => ?_)) hne
    have h := congrArg norm e
    simp [Complex.norm_exp, Real.exp_eq_one_iff, hs, width_pos.ne'] at h
  · have he : boxC =ᶠ[𝓝 s] fun z => (Complex.exp (z*width) - 1) / z :=
      (eventually_ne_nhds hne).mono fun z => boxC_eq
    exact (show DifferentiableAt ℂ (fun z => (Complex.exp (z*width) - 1) / z) s by fun_prop)
      |>.congr_of_eventuallyEq he

lemma moment_regular (hs : 0 < s.re) : moment s ≠ 0 ∧ DifferentiableAt ℂ moment s :=
  let h := boxC_regular hs.ne'
  let h' := boxC_regular (s := -s) (by simp [hs.ne'])
  ⟨mul_ne_zero h.1 h'.1, h.2.mul (h'.2.comp s differentiableAt_id.neg)⟩

private lemma tent_bound (y : ℝ) : boundedKernel (fun x => tent (x-y)) :=
  ⟨width, width_pos, fun x _ => by simp [abs_of_nonneg (tent_nonneg _), tent_le]⟩

open OAI.NumberTheory.BSD.RADCOM.C09.Energy (Lap) in
lemma tent_lap (hs : 0 < s.re) {y : ℝ} (hy : width < y) :
    xlap (fun x => tent (x-y)) s = Complex.exp (-s*y) * moment s := by
  have left : DifferentiableOn ℂ (xlap (fun x => tent (x-y))) {z | 0 < z.re} :=
    fun _ h => (xlap_diff (by unfold tent; fun_prop) (tent_bound y) h).differentiableWithinAt
  have right : DifferentiableOn ℂ (fun z => Complex.exp (-z*y) * moment z) {z | 0 < z.re} :=
    fun z h => ((show DifferentiableAt ℂ (fun w : ℂ => Complex.exp (-w*y)) z by fun_prop).mul
      (moment_regular h).2).differentiableWithinAt
  refine (left.analyticOnNhd (DirSeries.half_open _)).eqOn_of_preconnected_of_frequently_eq
    (right.analyticOnNhd (DirSeries.half_open _)) (DirSeries.half_conn _)
    (z₀ := ((1 : ℝ) : ℂ)) (by simp) (Zeta.axis_freq _ 1 ?_) hs
  intro a ha
  have hp := zero_lt_one.trans ha
  have h0 := width_pos.trans hy
  -- The tent is the second difference of a ramp.
  have h := ((Lap.ramp hp (sub_nonneg.mpr hy.le)).add
    (Lap.ramp hp (add_pos h0 width_pos).le)).sub ((Lap.ramp hp h0.le).const_mul 2)
  have e : lap (fun x => tent (x-y)) a =
      (Real.exp (-a*(y-width)) + Real.exp (-a*(y+width)) - 2*Real.exp (-a*y)) / a^2 := by
    rw [← h.eq]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [mul_comm]
    congr 1
    have := width_pos
    simp only [tent, abs_eq_max_neg, max_def]
    grind
  have n : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [xlap_real, e, moment, boxC_eq n, boxC_eq (neg_ne_zero.mpr n)]
  push_cast
  rw [show -(a:ℂ) * (y-width) = -(a:ℂ)*y+a*width by ring, mul_add,
    Complex.exp_add, Complex.exp_add, neg_mul (a:ℂ) width, Complex.exp_neg]
  have ne := Complex.exp_ne_zero ((a : ℂ) * width)
  field_simp
  ring

lemma tent_test_int (hs : 0 < s.re) (y : ℝ) :
    IntegrableOn (test (fun x => tent (x-y)) s) (Ioi 0) :=
  test_integrable (by unfold tent; fun_prop) (tent_bound y) hs

lemma tent_test_norm (hs : 0 < s.re) {y : ℝ} (hy : width < y) :
    (∫ x in Ioi 0, ‖test (fun x => tent (x-y)) s x‖) = Real.exp (-s.re*y) * momentR s.re := by
  simp_rw [test_norm, abs_of_nonneg (tent_nonneg _)]
  have h := tent_lap (s := (s.re:ℂ)) hs hy
  rw [xlap_real, moment_real] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

end OAI.NumberTheory.RankCircuits.HW
