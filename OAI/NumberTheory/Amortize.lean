/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Comparing slopes over many repetitions

If `n * x` exceeds `n * y` by at most a fixed amount for every `n`, then `x ≤ y`.
Dividing by `n` spreads the fixed amount over the repetitions.
-/

public section
namespace OAI.NumberTheory

/-- A bound that holds for every number of repetitions, up to a fixed cost, holds without it. -/
lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  by_contra! hy
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (x - y)))
  have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
  have hlt : c < n * (x - y) :=
    (div_lt_iff₀ (sub_pos.mpr hy)).mp ((le_max_right _ _).trans_lt hn)
  linarith [h n hpos]

end OAI.NumberTheory
