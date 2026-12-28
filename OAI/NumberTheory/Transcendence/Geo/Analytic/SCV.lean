/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Joint holomorphy of the q-Pochhammer product

Use the unit circle centered at a in the second variable. At a + u the Cauchy
kernel for w is the geometric series with ratio (w - a) / u when ‖w - a‖ < 1.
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

lemma mean_eq (f : ℂ → ℂ) (a : ℂ) (g : C(Circle, ℂ))
    (h : ∀ u : Circle, g u = f (a + (u : ℂ))) : mean g = Real.circleAverage f a 1 := by
  simp [mean, h, Real.circleAverage, circleMap]

public theorem analyticAt_pochhammer {q a : ℂ} (hq : ‖q‖ < 1)
    : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ ∏' n : ℕ, (1 - p.2 * p.1 ^ n)) (q, a) := by
  let b : C(Circle, ℂ) := ⟨fun u ↦ a + (u : ℂ), continuous_const.add continuous_subtype_val⟩
  let g (z : ℂ) := ∏' n : ℕ, (1 - z ^ n • b)
  obtain ⟨ρ, hqρ, hρ⟩ := exists_between hq
  have hprod := boundary_prod b ((norm_nonneg q).trans hqρ.le) hρ
  have hqmem : q ∈ ball (0 : ℂ) ρ := by simpa using hqρ
  have hg : AnalyticAt ℂ g q := by
    refine (TendstoLocallyUniformlyOn.differentiableOn hprod ?_ isOpen_ball).analyticAt
      (isOpen_ball.mem_nhds hqmem)
    filter_upwards with s
    fun_prop
  -- Expand the Cauchy kernel in powers of w - a in the same sup norm.
  let v : C(Circle, ℂ) := ⟨fun u ↦ (↑(u⁻¹) : ℂ), continuous_subtype_val.comp continuous_inv⟩
  let K (w : ℂ) := Ring.inverse (1 - (w - a) • v)
  have hratio : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (p.2 - a) • v) (q, a) :=
    (analyticAt_snd.sub analyticAt_const).smul analyticAt_const
  have hK : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ K p.2) (q, a) :=
    (analyticAt_inverse_one_sub ℂ _).comp_of_eq hratio (by simp)
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ mean (K p.2 * g p.1)) (q, a) :=
    (mean.analyticAt _).comp (hK.mul (hg.comp_of_eq analyticAt_fst rfl))
  refine h.congr ?_
  filter_upwards [prod_mem_nhds (isOpen_ball.mem_nhds hqmem)
    (ball_mem_nhds a zero_lt_one)] with ⟨z, w⟩ ⟨hz, hw⟩
  have hsmall : ‖(w - a) • v‖ < 1 := by
    rw [norm_smul]
    simpa [v, ContinuousMap.norm_eq_iSup_norm, mem_ball, dist_eq_norm] using hw
  have hsum := hasSum_geom_series_inverse _ hsmall
  have hKu (u : Circle) : K w u = (u : ℂ) / (a + u - w) := by
    have hu : ‖(w - a) / (u : ℂ)‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
    have hgeom := hasSum_geometric_of_norm_lt_one hu
    rw [one_sub_div u.coe_ne_zero, inv_div, sub_sub_eq_add_sub, add_comm (u : ℂ)] at hgeom
    refine (ContinuousMap.hasSum_apply hsum u).unique ?_
    simpa [v, div_eq_mul_inv] using hgeom
  -- Apply the Cauchy integral to the convergent finite products on the circle.
  have hlim := (mean.continuous.tendsto _).comp
    (Tendsto.const_mul (K w) (hprod.hasProd hz))
  refine (HasProd.tprod_eq ?_).symm
  refine hlim.congr fun s ↦ ?_
  have hf : Differentiable ℂ (fun t ↦ ∏ n ∈ s, (1 - t * z ^ n)) := by
    fun_prop
  rw [← hf.diffContOnCl.circleAverage_smul_div (c := a) (R := 1) (by simpa using hw)]
  refine mean_eq _ a _ fun u ↦ ?_
  simp [ContinuousMap.prod_apply, hKu, b, mul_comm (z ^ _)]

end OAI.NumberTheory.Transcendence.Analytic
