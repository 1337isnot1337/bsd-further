/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Codes

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

variable {X Y : Type*}

/--
Read `u` as a ratio drawn from systems `U * G^d` (denominator)
and `U * G^n` (numerator).
-/
def Draw (u : X → ℂ) (U G : Submodule ℂ (X → ℂ)) (d n : ℕ) : Prop :=
  ∃ b : X → ℂ, (∀ x, b x ≠ 0) ∧ b ∈ U * G ^ d ∧ b * u ∈ U * G ^ n

namespace Draw

variable {u v : X → ℂ} {U V G : Submodule ℂ (X → ℂ)} {d n d' n' : ℕ}

theorem zero_zero : Draw u U G 0 0 ↔ Below (cell u) U := by simp [Draw, below_cell]

open scoped Pointwise in
theorem mono (h : Draw u U G d n) (le : Below U V) : Draw u V G d n := by
  obtain ⟨b, nz, den, num⟩ := h
  obtain ⟨k, knz, hk⟩ := Below.iff_smul.mp le
  have step m : k • (U * G ^ m) ≤ V * G ^ m := by
    rw [← smul_mul_assoc]
    exact mul_le_mul' hk le_rfl
  refine ⟨k * b, fun x => mul_ne_zero (knz x) (nz x), ?_, ?_⟩
  · exact step d (Submodule.smul_mem_pointwise_smul _ k _ den)
  · rw [mul_assoc]
    exact step n (Submodule.smul_mem_pointwise_smul _ k _ num)

theorem mul (h : Draw u U G d n) (h' : Draw v V G d' n')
    : Draw (u * v) (U * V) G (d + d') (n + n') := by
  obtain ⟨b, nz, den, num⟩ := h
  obtain ⟨b', nz', den', num'⟩ := h'
  refine ⟨b * b', fun x => mul_ne_zero (nz x) (nz' x), ?_, ?_⟩
  · rw [pow_add, mul_mul_mul_comm U]
    exact Submodule.mul_mem_mul den den'
  · rw [pow_add, mul_mul_mul_comm U, mul_mul_mul_comm b]
    exact Submodule.mul_mem_mul num num'

end Draw

end OAI.NumberTheory.RankCircuits.Spectral
