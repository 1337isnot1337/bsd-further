/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace
import Mathlib.Analysis.Real.Cardinality
import OAI.NumberTheory.BSD.RADCOM.ST.RotationFacts
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.RealParts
import OAI.NumberTheory.BSD.RADCOM.ST.Vague

@[expose] public noncomputable section

namespace OAI.NumberTheory.RankCircuits.Window.Echo

open BSD.RADCOM Filter MeasureTheory Real
open scoped Quaternion

def HaarTraces : Prop :=
  ∀ E : Curve, ∃ (B : EvalBase.{1}) (G : QGroup) (R : Rotation B G),
    G.Full ∧ R.Haar ∧ R.Trace E.tr

def Pairs (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : Prop :=
  ∀ T : ℝ, ∀ {ε : ℝ}, 0 < ε →
    ∃ p ∈ S, ∃ q ∈ S, T < logp p ∧ T < logp q ∧ |2 * logp p - 2 * logp q| < ε ∧
      |cos (2 * θ p) - (-1)| < ε ∧ |cos (2 * θ q) - 1| < ε

private lemma infinite_of_full {G : QGroup} (h : G.Full) : Infinite G := by
  rw [← not_finite_iff_infinite]
  intro hfin
  let f : (Σ n : ℕ, Fin n → G) → ℝ := fun u => (∑ i, (u.2 i : ℍ)).re
  have hf : Function.Surjective f := by
    intro r
    obtain ⟨n, _, g, hg⟩ := h.sum (r : ℍ)
    exact ⟨⟨n, g⟩, by simp [f, hg]⟩
  exact not_countable (Function.Surjective.countable hf)

private lemma near_angle {B : EvalBase} {G : QGroup} {R : Rotation B G}
    (haar : R.Haar) (g : G) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ x : B.Site, |logp x.1 - n| < ε / 5 ∧
      |cos (2 * arccos (R.h x.1 x.2 : ℍ).re) - cos (2 * arccos (g : ℍ).re)| < ε := by
  let U : Set (BSD.RADCOM.Z G) := {z | |z.t| < ε / 5 ∧
    |cos (2 * arccos (z.g : ℍ).re) - cos (2 * arccos (g : ℍ).re)| < ε}
  have ho : IsOpen U := by
    rw [show U = _ from Set.ofPred_and]
    apply IsOpen.inter <;> exact isOpen_lt (by fun_prop) continuous_const
  obtain ⟨c, hc, h⟩ := VagueTendsto.near_support haar (x := (⟨0, g⟩ : BSD.RADCOM.Z G))
    (by rw [Measure.support_eq_univ]; trivial) (ho.mem_nhds (by simp [U, he, show 0 < ε/5 by positivity]))
  filter_upwards [h] with n hn
  rw [Rotation.window, Measure.map_apply (R.measurable_θ n) ho.measurableSet] at hn
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero ((ENNReal.ofReal_pos.mpr hc).trans_le hn).ne'
  exact ⟨x, hx⟩

/-- The same late window meets neighborhoods of rotations with real parts zero and one. -/
theorem pairs (h : HaarTraces) (E : Curve) {S : Set Nat.Primes} (hs : Sᶜ.Finite) :
    Pairs S (fun p => arccos ((E.tr p : ℝ) / (2 * √p.val))) := by
  let θ (p : Nat.Primes) := arccos ((E.tr p : ℝ) / (2 * √p.val))
  change Pairs S θ
  intro T ε he
  obtain ⟨B, G, R, hG, haar, tr⟩ := h E
  have := infinite_of_full hG
  obtain ⟨g, hg⟩ := QGroup.exists_re (G := G) le_rfl zero_le_one
  obtain ⟨M, hM⟩ := (hs.image logp).bddAbove
  obtain ⟨n, ⟨p, hp, h₁⟩, ⟨q, hq, h₂⟩, hn⟩ :=
    ((near_angle haar g he).and ((near_angle haar 1 he).and (eventually_gt_atTop (max T M + ε)))).exists
  have good (x : B.Site) (hx : |logp x.1 - n| < ε / 5) :
      x.1.val ∈ S ∧ T < logp x.1 ∧ cos (2 * θ x.1) = cos (2 * arccos (R.h x.1 x.2 : ℍ).re) := by
    have hl : max T M < logp x.1 := by linarith [(abs_lt.mp hx).1]
    rw [max_lt_iff] at hl
    have hv : x.1.val ∈ S := not_not.mp (fun bad => hl.2.not_ge (hM ⟨x.1, bad, rfl⟩))
    have pos : 0 < (x.1.val.val : ℝ) := by exact_mod_cast x.1.val.prop.pos
    refine ⟨hv, hl.1, ?_⟩
    unfold θ
    rw [← tr x.1 x.2, mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨hp', hpT, hpθ⟩ := good p hp
  obtain ⟨hq', hqT, hqθ⟩ := good q hq
  refine ⟨_, hp', _, hq', hpT, hqT, ?_, ?_, ?_⟩
  · rw [abs_lt] at hp hq ⊢
    constructor <;> linarith
  · rw [hpθ]
    simpa [hg, mul_div_cancel₀] using h₁
  · rw [hqθ]
    norm_num at h₂
    exact h₂

end OAI.NumberTheory.RankCircuits.Window.Echo
