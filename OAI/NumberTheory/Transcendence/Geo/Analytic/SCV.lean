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

On the circle z = a + u with ‖u‖ = 1, the finite products converge locally
uniformly in q for ‖q‖ < 1 in the sup norm. Their limit is holomorphic in q.
For ‖w - a‖ < 1 the denominator z - w never vanishes on the circle. Inversion
in the algebra of continuous functions makes the Cauchy kernel (z - a) / (z - w)
holomorphic in w. Apply Cauchy's formula to each finite product in the second
variable and pass to the limit by continuity of the average.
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
  -- The Cauchy denominator is a unit on the boundary for every interior point.
  let d (w : ℂ) := b - ContinuousMap.const Circle w
  have hne {w : ℂ} (hw : w ∈ ball a 1) (u : Circle) : d w u ≠ 0 := by
    change a + (u : ℂ) - w ≠ 0
    apply sub_ne_zero.mpr
    rintro rfl
    simp [mem_ball, dist_eq_norm] at hw
  have hunit {w : ℂ} (hw : w ∈ ball a 1) : IsUnit (d w) :=
    (d w).isUnit_iff_forall_ne_zero.mpr (hne hw)
  let K (w : ℂ) := d a * Ring.inverse (d w)
  have hK : AnalyticAt ℂ K a := by
    have hd : AnalyticAt ℂ d a :=
      analyticAt_const.sub ((ContinuousLinearMap.const ℂ Circle).analyticAt a)
    have hinv := analyticAt_inverse (𝕜 := ℂ) (hunit (mem_ball_self zero_lt_one)).unit
    exact analyticAt_const.mul (hinv.comp_of_eq hd rfl)
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ mean (K p.2 * g p.1)) (q, a) :=
    (mean.analyticAt _).comp ((hK.comp_of_eq analyticAt_snd rfl).mul
      (hg.comp_of_eq analyticAt_fst rfl))
  refine h.congr ?_
  filter_upwards [prod_mem_nhds (isOpen_ball.mem_nhds hqmem)
    (ball_mem_nhds a zero_lt_one)] with ⟨z, w⟩ ⟨hz, hw⟩
  have hKu (u : Circle) : K w u = d a u / d w u := by
    apply eq_div_of_mul_eq (hne hw u)
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel_right (d w) (d a) (hunit hw)) u
  -- Apply the Cauchy integral to the convergent finite products on the circle.
  have hlim := (mean.continuous.tendsto _).comp
    (Tendsto.const_mul (K w) (hprod.hasProd hz))
  refine (HasProd.tprod_eq ?_).symm
  refine hlim.congr fun s ↦ ?_
  have hf : Differentiable ℂ (fun t ↦ ∏ n ∈ s, (1 - t * z ^ n)) := by
    fun_prop
  rw [← hf.diffContOnCl.circleAverage_smul_div (c := a) (R := 1) (by simpa using hw)]
  refine mean_eq _ a _ fun u ↦ ?_
  simp [ContinuousMap.prod_apply, hKu, d, b, mul_comm (z ^ _)]

end OAI.NumberTheory.Transcendence.Analytic
