/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Lap.Scalar

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


open Lap

variable (S : Set Nat.Primes)

def LargeBounds (θ : Nat.Primes → ℝ) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∀ᶠ X in atTop, ∃ z, |z| ≤ X^11 ∧
    SepBound (X^90) (X^24) (profile S X z (width^2*c) (K S θ))

theorem radial_of_large {θ r} (hf : KernelFacts S)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ d, 0 ≤ d → |K S θ d| ≤ C) (hb : LargeBounds S θ r) :
    RadialScores S θ r := by
  refine ⟨?_, fun c hc => ?_⟩
  · obtain ⟨C,hC,hK⟩ := hp
    exact ⟨C,0,hC,by simpa using hK⟩
  obtain ⟨c',hcc,hc'⟩ := exists_between hc
  have he : 0 < width^2*(c'-c)/3 :=
    div_pos (mul_pos (pow_pos width_pos _) (sub_pos.mpr hcc)) (by norm_num)
  have hl : Tendsto (fun σ : ℝ => σ⁻¹ ^ ((89:ℕ):ℝ)⁻¹) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_inv_nhdsGT_zero
  filter_upwards [hl.eventually (hb _ hc'), hl.eventually
    (scalar_score hf (continuous_K S θ) hp (width^2*c') he), self_mem_nhdsWithin]
    with σ h hs hσ
  obtain ⟨z,hz,h⟩ := h
  specialize hs hz h
  rw [rpow_inv_natCast_pow (inv_nonneg.mpr (Set.mem_Ioi.mp hσ).le) (by decide), inv_inv] at hs
  linarith only [hs]

end OAI.NumberTheory.RankCircuits.Window
