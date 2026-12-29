/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Area

/-!
# Real centered-tail layers

Scalar layer formulas for first and second moment (for `Recognition`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Layers

/-- Tail mass centered at the step profile for zero. -/
def tail (μ : Measure ℝ) (t : ℝ) : ℝ := μ.real (Ici t) - if t ≤ 0 then μ.real univ else 0

/-- `f` on the oriented interval from 0 to `x`. -/
def ker (f : ℝ → ℝ) (x t : ℝ) : ℝ := (if t ≤ x then f t else 0) - (if t ≤ 0 then f t else 0)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}

lemma ker_integral (hf : Continuous f) (x : ℝ) :
    Integrable (ker f x) ∧ (∫ t, ker f x t) = ∫ t in (0 : ℝ)..x, f t := by
  have e : ker f x = fun t => (Ioc 0 x).indicator f t - (Ioc x 0).indicator f t := by
    ext
    simp only [ker, indicator_apply, mem_Ioc]
    grind
  rw [e]
  have hi (a b : ℝ) : Integrable ((Ioc a b).indicator f) :=
    hf.integrableOn_Ioc.integrable_indicator measurableSet_Ioc
  refine ⟨(hi ..).sub (hi ..), ?_⟩
  rw [integral_sub (hi ..) (hi ..), integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc]
  rfl

lemma ker_tail (t : ℝ) : (∫ x, ker f x t ∂μ) = f t * tail μ t := by
  have e : (fun x => ker f x t) =
      fun x => (Ici t).indicator (fun _ => f t) x - (if t ≤ 0 then f t else 0) := by
    ext; simp [ker, indicator_apply]
  rw [e, integral_sub ((integrable_const _).indicator measurableSet_Ici) (integrable_const _),
    integral_indicator_const _ measurableSet_Ici, integral_const, smul_eq_mul, smul_eq_mul, tail]
  split <;> ring

/-- Integrate the oriented layers of a random interval. Each sample may have
its own integrand. Constant sign along that interval makes the absolute integral
equal to the norm of the prescribed primitive. -/
lemma integral_ker {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]
    {x : Ω → ℝ} {g : Ω → ℝ → ℝ} {F : Ω → ℝ}
    (hx : Measurable x) (hg : Measurable (Function.uncurry g)) (hc : ∀ ω, Continuous (g ω))
    (hsign : ∀ ω, 0 ≤ ker (g ω) (x ω) ∨ ker (g ω) (x ω) ≤ 0)
    (he : ∀ ω, (∫ t in (0 : ℝ)..x ω, g ω t) = F ω) (hF : Integrable F ν) :
    Integrable (fun t => ∫ ω, ker (g ω) (x ω) t ∂ν) ∧
    (∫ t, ∫ ω, ker (g ω) (x ω) t ∂ν) = ∫ ω, F ω ∂ν := by
  let K ω := ker (g ω) (x ω)
  have ex (ω) : (∫ t, K ω t) = F ω := (ker_integral (hc ω) _).2.trans (he ω)
  have hn (ω) : (∫ t, ‖K ω t‖) = ‖F ω‖ := by
    rw [← ex]
    simp only [Real.norm_eq_abs]
    have h : 0 ≤ K ω ∨ K ω ≤ 0 := hsign ω
    rcases h with h | h
    · simp only [show ∀ t, |K ω t| = K ω t from fun t => abs_of_nonneg (h t),
        abs_of_nonneg (integral_nonneg h)]
    · simp only [show ∀ t, |K ω t| = -K ω t from fun t => abs_of_nonpos (h t),
        abs_of_nonpos (integral_nonpos h), integral_neg]
  have hp : Integrable (Function.uncurry K) (ν.prod volume) := by
    rw [integrable_prod_iff]
    · exact ⟨.of_forall fun ω => (ker_integral (hc ω) (x ω)).1,
        by simpa only [Function.uncurry, hn] using hF.norm⟩
    · apply Measurable.aestronglyMeasurable
      exact Measurable.sub (.ite (measurableSet_le measurable_snd (hx.comp measurable_fst))
        hg measurable_const) (.ite (measurableSet_le measurable_snd measurable_const)
        hg measurable_const)
  exact ⟨hp.integral_prod_right,
    (integral_integral_swap hp).symm.trans (integral_congr_ae (.of_forall ex))⟩

lemma ker_const_sign (x y : ℝ) :
    0 ≤ ker (fun _ => y) x ∨ ker (fun _ => y) x ≤ 0 := by
  by_cases h : 0 ≤ x ↔ 0 ≤ y
  · left; intro t; change (0 : ℝ) ≤ _; unfold ker; grind
  · right; intro t; change _ ≤ (0 : ℝ); unfold ker; grind

lemma tail_mean (h : Integrable (fun x => x) μ) :
    Integrable (tail μ) ∧ (∫ t, tail μ t) = ∫ x, x ∂μ := by
  simpa only [ker_tail, one_mul] using integral_ker measurable_id' (g := fun _ _ => 1)
    measurable_const (fun _ => continuous_const) (fun x => ker_const_sign x 1) (by simp) h

lemma tail_square (h : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun t => (2 * t) * tail μ t) ∧
    (∫ t, (2 * t) * tail μ t) = ∫ x, x ^ 2 ∂μ := by
  simp only [← ker_tail]
  refine integral_ker measurable_id' (g := fun _ t => 2 * t) (measurable_const.mul measurable_snd)
    (fun _ => by fun_prop) (fun x => Or.inl ?_) (fun x => ?_) h
  · intro t
    change (0 : ℝ) ≤ _; unfold ker; grind
  · rw [intervalIntegral.integral_const_mul, integral_id]; ring

lemma tail_both (h : Integrable (fun x => x) μ) (k : Integrable (fun x => x ^ 2) μ) :
    Integrable (fun t => (1 + |t|) * tail μ t) := by
  simp only [add_mul, one_mul]
  refine (tail_mean h).1.add ((tail_square k).1.mono
    (continuous_abs.aestronglyMeasurable.mul (tail_mean h).1.1) (.of_forall fun t => ?_))
  simp only [Real.norm_eq_abs, abs_mul, abs_abs, show |(2 : ℝ)| = 2 from by norm_num]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg t]) (abs_nonneg _)

lemma tail_left (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ContinuousWithinAt (fun s => μ.real (Ici s)) (Iic t) t := by
  unfold ContinuousWithinAt
  have e (s : ℝ) : μ.real (Ici s) = ∫ x, (Ici s).indicator (fun _ => (1 : ℝ)) x ∂μ := by
    rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_one]
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun s => ((integrable_const _).indicator measurableSet_Ici).1)
    (.of_forall fun _ => .of_forall fun _ => by rw [indicator_apply]; split <;> simp)
    (integrable_const _) (.of_forall fun x => tendsto_const_nhds.congr' ?_)
  rcases le_or_gt t x with h | h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [indicator_of_mem (mem_Ici.mpr h), indicator_of_mem (mem_Ici.mpr ((mem_Iic.mp hs).trans h))]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s hs
    rw [indicator_of_notMem (mt mem_Ici.mp h.not_ge),
      indicator_of_notMem (mt mem_Ici.mp (show x < s from hs).not_ge)]

end OAI.NumberTheory.HeckeWeil.AR.Layers
