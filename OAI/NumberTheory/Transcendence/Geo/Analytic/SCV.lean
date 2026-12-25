/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Units

/-!
# Joint holomorphy of the q-Pochhammer product

Take boundary values in the second variable on a circle about zero.
For ‖q‖ < 1 the finite products converge locally uniformly in q in the sup norm.
This gives a holomorphic boundary function. Apply Cauchy's formula to each finite
product in the second variable and pass to the limit by continuity of the average.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic

open Set Metric Filter MeasureTheory

lemma boundary_prod {A : Type*} [NormedCommRing A] [NormOneClass A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (b : A) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    HasProdLocallyUniformlyOn (fun n : ℕ ↦ fun z : ℂ ↦ 1 - z ^ n • b)
      (fun z ↦ ∏' n : ℕ, (1 - z ^ n • b)) (ball 0 ρ) := by
  simp only [sub_eq_add_neg]
  have hsum := (summable_geometric_of_lt_one hρ hρ').mul_right ‖b‖
  refine hsum.hasProdLocallyUniformlyOn_nat_one_add (f := fun n z ↦ -(z ^ n • b))
    isOpen_ball (.of_forall fun n z hz ↦ ?_) (fun n ↦ by fun_prop)
  have hz' : ‖z‖ < ρ := by simpa using hz
  rw [norm_neg, norm_smul, norm_pow]
  gcongr

attribute [local instance] Measure.Subtype.measureSpace

local instance : IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) (2 * Real.pi))) :=
  ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact measure_Icc_lt_top⟩

/-- The average over angles, a continuous functional on boundary data. -/
def mean : C(Icc (0 : ℝ) (2 * Real.pi), ℂ) →L[ℂ] ℂ :=
  (2 * Real.pi)⁻¹ • (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 volume ℂ)

lemma mean_eq (f : ℂ → ℂ) (r : ℝ) (g : C(Icc (0 : ℝ) (2 * Real.pi), ℂ))
    (h : ∀ θ, g θ = f (circleMap 0 r θ)) : mean g = Real.circleAverage f 0 r := by
  change (2 * Real.pi)⁻¹ • L1.integralCLM' ℂ (ContinuousMap.toLp 1 volume ℂ g) = _
  rw [← L1.integral_eq', L1.integral_eq_integral,
    integral_congr_ae (ContinuousMap.coeFn_toLp volume g), integral_congr_ae (.of_forall h),
    integral_subtype measurableSet_Icc (fun θ ↦ f (circleMap 0 r θ)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le, Real.circleAverage]

public theorem analyticAt_pochhammer {q a : ℂ} (hq : ‖q‖ < 1)
    : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ ∏' n : ℕ, (1 - p.2 * p.1 ^ n)) (q, a) := by
  obtain ⟨r, hr⟩ := exists_gt ‖a‖
  have hr' : |r| = r := abs_of_pos ((norm_nonneg a).trans_lt hr)
  let b : C(Icc (0 : ℝ) (2 * Real.pi), ℂ) := ⟨fun θ ↦ circleMap 0 r θ, by fun_prop⟩
  let g (z : ℂ) := ∏' n : ℕ, (1 - z ^ n • b)
  have hu {w : ℂ} (hw : ‖w‖ < r) : IsUnit (b - w • 1) := by
    refine (ContinuousMap.isUnit_iff_forall_isUnit _).2 fun θ ↦ isUnit_iff_ne_zero.2 ?_
    refine sub_ne_zero.2 fun h ↦ hw.ne ?_
    simpa [b, hr'] using (congrArg norm h).symm
  have : Nonempty (Icc (0 : ℝ) (2 * Real.pi)) := ⟨⟨0, by simp [Real.pi_nonneg]⟩⟩
  obtain ⟨ρ, hqρ, hρ⟩ := exists_between hq
  have hprod := boundary_prod b ((norm_nonneg q).trans hqρ.le) hρ
  have hqmem : q ∈ ball (0 : ℂ) ρ := by simpa using hqρ
  have hg : AnalyticAt ℂ g q := by
    refine (TendstoLocallyUniformlyOn.differentiableOn hprod ?_ isOpen_ball).analyticAt
      (isOpen_ball.mem_nhds hqmem)
    filter_upwards with s
    fun_prop
  have hd : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ b - p.2 • 1) (q, a) :=
    analyticAt_const.sub (analyticAt_snd.smul analyticAt_const)
  have hi : AnalyticAt ℂ Ring.inverse (b - a • 1) := analyticAt_inverse (hu hr).unit
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ mean (b * Ring.inverse (b - p.2 • 1) * g p.1)) (q, a) :=
    (mean.analyticAt _).comp ((analyticAt_const.mul (hi.comp_of_eq hd rfl)).mul
      (hg.comp_of_eq analyticAt_fst rfl))
  refine h.congr ?_
  have ha : a ∈ {w : ℂ | ‖w‖ < r} := hr
  filter_upwards [prod_mem_nhds (isOpen_ball.mem_nhds hqmem)
    ((isOpen_lt continuous_norm continuous_const).mem_nhds ha)] with ⟨z, w⟩ ⟨hz, hw⟩
  change ‖w‖ < r at hw
  have hv : ∀ θ, Ring.inverse (b - w • 1) θ = (circleMap 0 r θ - w)⁻¹ := by
    intro θ
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    simpa [b] using DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu hw)) θ
  -- Apply the Cauchy integral to the convergent finite products on the circle.
  have hlim := (mean.continuous.tendsto _).comp
    (Tendsto.const_mul (b * Ring.inverse (b - w • 1)) (hprod.hasProd hz))
  refine (HasProd.tprod_eq ?_).symm
  refine hlim.congr fun s ↦ ?_
  have hf : Differentiable ℂ (fun t ↦ ∏ n ∈ s, (1 - t * z ^ n)) := by
    fun_prop
  rw [← hf.diffContOnCl.circleAverage_smul_div (c := 0) (R := r) (by simpa [hr'] using hw)]
  refine mean_eq _ r _ fun θ ↦ ?_
  simp [ContinuousMap.prod_apply, hv, b, div_eq_mul_inv, mul_comm (z ^ _)]

end OAI.NumberTheory.Transcendence.Analytic
