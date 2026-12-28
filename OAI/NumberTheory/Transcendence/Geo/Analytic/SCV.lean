/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units

/-!
# Joint holomorphy of the q-Pochhammer product

Parametrize the boundary in the second variable by u ↦ r * u on the unit circle.
For ‖q‖ < 1 the finite products converge locally uniformly in q in the sup norm.
This gives a holomorphic boundary function. Apply Cauchy's formula to each finite
product in the second variable and pass to the limit by continuity of the average.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Analytic

open Metric Filter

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

/-- The angular average of continuous data on the unit circle. -/
def mean : C(Circle, ℂ) →L[ℂ] ℂ where
  toFun g := (2 * Real.pi)⁻¹ • ∫ θ in 0..2 * Real.pi, g (Circle.exp θ)
  map_add' f g := by
    simp only [ContinuousMap.add_apply, ← smul_add]
    congr 1
    exact intervalIntegral.integral_add
      ((f.comp Circle.exp).continuous.intervalIntegrable _ _)
      ((g.comp Circle.exp).continuous.intervalIntegrable _ _)
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, intervalIntegral.integral_smul, RingHom.id_apply]
    rw [smul_comm]
  cont := by fun_prop

lemma mean_eq (f : ℂ → ℂ) (r : ℝ) (g : C(Circle, ℂ))
    (h : ∀ u : Circle, g u = f (r * (u : ℂ))) : mean g = Real.circleAverage f 0 r := by
  simp [mean, h, Real.circleAverage, circleMap_zero]

public theorem analyticAt_pochhammer {q a : ℂ} (hq : ‖q‖ < 1)
    : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ ∏' n : ℕ, (1 - p.2 * p.1 ^ n)) (q, a) := by
  obtain ⟨r, hr⟩ := exists_gt ‖a‖
  have hr' : |r| = r := abs_of_pos ((norm_nonneg a).trans_lt hr)
  let b : C(Circle, ℂ) := ⟨fun u ↦ r * (u : ℂ), continuous_const.mul continuous_subtype_val⟩
  let g (z : ℂ) := ∏' n : ℕ, (1 - z ^ n • b)
  have hu {w : ℂ} (hw : ‖w‖ < r) : IsUnit (b - w • 1) := by
    refine (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun u ↦ ?_
    refine sub_ne_zero.2 fun h ↦ hw.ne ?_
    simpa [b, norm_mul, hr'] using (congrArg norm h).symm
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
  have hv (u : Circle) : Ring.inverse (b - w • 1) u = (b u - w)⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    simpa using DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu hw)) u
  -- Apply the Cauchy integral to the convergent finite products on the circle.
  have hlim := (mean.continuous.tendsto _).comp
    (Tendsto.const_mul (b * Ring.inverse (b - w • 1)) (hprod.hasProd hz))
  refine (HasProd.tprod_eq ?_).symm
  refine hlim.congr fun s ↦ ?_
  have hf : Differentiable ℂ (fun t ↦ ∏ n ∈ s, (1 - t * z ^ n)) := by
    fun_prop
  rw [← hf.diffContOnCl.circleAverage_smul_div (c := 0) (R := r) (by simpa [hr'] using hw)]
  refine mean_eq _ r _ fun u ↦ ?_
  simp [ContinuousMap.prod_apply, hv, b, div_eq_mul_inv, mul_comm (z ^ _)]

end OAI.NumberTheory.Transcendence.Analytic
