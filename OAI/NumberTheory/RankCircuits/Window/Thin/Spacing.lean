/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window


variable {ι : Type*}

/-- Pair and three-point separation for a finite sample. -/
structure Separated (x : ι → ℝ) : Prop where
  spaced : ∀ i j, i ≠ j → 100 < |x i - x j|
  avoid : ∀ i j k, i ≠ j →
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
      10 < |a * x i + b * x j - ((a:ℝ)+b) * x k|

end OAI.NumberTheory.RankCircuits.Window
