/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Bose.Represent
public import OAI.NumberTheory.RankCircuits.Bose.Hinge
public import OAI.NumberTheory.RankCircuits.Momentum.Absolute
public import OAI.NumberTheory.RankCircuits.Momentum.Tails
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open Chip OAI.NumberTheory.ExtendedRiemannHypothesis Momentum MeasureTheory Filter Topology
open scoped Classical RealInnerProductSpace

section Real

open Set Real

-- The terms in the logarithm series are positive and their integrals
-- are 1/(n+1)^2. In particular the integral of the sum is nonzero.
private lemma kernel_integrable :
    IntegrableOn (fun x => -log (1 - exp (-x))) (Ioi 0) := by
  let f (n : ℕ) (x : ℝ) := exp (-((n:ℝ)+1) * x) / (n+1)
  have hi (n) : IntegrableOn (f n) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (show 0 < (n:ℝ)+1 by positivity)) 0).integrable.div_const _
  have hI (n) : ∫ x in Ioi 0, f n x = 1 / ((n:ℝ)+1)^2 := by
    unfold f
    rw [integral_div, integral_exp_mul_Ioi (neg_neg_of_pos (show 0 < (n:ℝ)+1 by positivity))]
    rw [mul_zero, exp_zero, neg_div_neg_eq, div_div, sq]
  have hs : Summable fun n : ℕ => 1 / ((n:ℝ)+1)^2 := by
    simpa using (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  refine Integrable.of_integral_ne_zero ?_
  have h (x : ℝ) (hx : 0 < x) : -log (1 - exp (-x)) = ∑' n, f n x := by
    have s := hasSum_pow_div_log_of_abs_lt_one (x := exp (-x)) (by simpa using hx)
    simpa only [f, ← exp_nat_mul, Nat.cast_add, Nat.cast_one, neg_mul, mul_neg] using s.tsum_eq.symm
  rw [setIntegral_congr_fun measurableSet_Ioi h,
    ← integral_tsum_of_summable_integral_norm (fun n => (hi n).integrable)]
  · simp_rw [hI]
    exact (hs.tsum_pos (fun _ => by positivity) 0 (by positivity)).ne'
  · have nn (n x) : ‖f n x‖ = f n x := Real.norm_of_nonneg (by unfold f; positivity)
    simp_rw [nn, hI]
    exact hs

end Real

variable
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} {K S : Type} [Field K]

/-- Identify the momentum law from its single-hinge prices. -/
theorem momentum_of_hinge
    {μ : Measure E} [SFinite μ]
    {T : ℝ} (ht : 0 < T) (h : Hinge.Transform μ (fun x a => hingeCost ‖x‖ (a / T)))
    : μ = ν E T := by
  have dd (a b c : ℝ) : a / b / c = a / (b * c) := by ring
  apply h.unique

  · refine ⟨?_, fun x a ha => ⟨integrable_hinge_ν x ha ht, ?_⟩⟩
    · have hν : ν E T {0} = 0 := le_antisymm ((ν_le_Λ _ _ _).trans_eq (Λ_singleton_zero _)) bot_le
      simpa [ae_iff, Set.ofPred_eq_eq_singleton] using hν
    · rw [integral_hinge_ν x ha ht]
      simp [hingeCost, neg_div, dd]
  · intro x
    by_cases hx : x = 0
    · simp [hingeCost, hx]
    have hj :=
      (integrableOn_Ioi_comp_mul_left_iff
          (fun y => - Real.log (1 - Real.exp (-y)))
          0 (inv_pos.mpr (mul_pos ht (norm_pos_iff.mpr hx)))).mpr
        (by rw [mul_zero]; exact kernel_integrable)
    simpa only [hingeCost, neg_neg, neg_div, dd, inv_mul_eq_div, IntegrableOn] using
      hj.integrable.const_mul ‖x‖

/-- Temperatures tending to a fixed positive value. -/
theorem Air.formula
    (A : Air ι E K S)
    {t : ι → ℝ} {T : ℝ} (hp : 0 < T) (ht : Tendsto t A.u (𝓝 T))
    {r F} (hf : Good r F)
    : Integrable (gain r F) (ν E T) ∧ Tendsto
      (fun i => thermal (A.price i) (A.site i) (t i) r F)
      A.u (𝓝 (∫ k, gain r F k ∂ν E T)) := by
  let L : Heat ι E K S := ⟨A, t, T, hp, ht⟩
  obtain ⟨μ, hμ, h0, hi, hg, hh⟩ := L.represent hf
  have e : μ = ν E T := by
    apply momentum_of_hinge hp
    simpa only [Heat.rate, neg_neg] using
      (show Hinge.Transform μ (fun x a => L.rate ⟨x, -a⟩) from ⟨h0, hh⟩)
  rw [← e, hg]
  exact ⟨hi, L.tendsto_thermal hf⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma gain_le_iff (r : Pair E) (F : Finset (Pair E)) (k : E) (s : ℝ) :
    gain r F k ≤ s ↔ 0 ≤ s ∧
      ∀ p ∈ F, ⟪p.site - r.site, k⟫ + p.score - r.score ≤ s := by
  have e (p : Pair E) : linear p k 1 - linear r k 1 =
      ⟪p.site - r.site, k⟫ + p.score - r.score := by
    rw [inner_sub_left,linear,linear]; ring
  simp [gain,excess, Finset.sup'_le_iff,e]

end OAI.NumberTheory.RankCircuits.Bose
