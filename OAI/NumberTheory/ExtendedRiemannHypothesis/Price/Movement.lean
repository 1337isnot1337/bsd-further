/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.QPrice.Movement
import OAI.NumberTheory.RankCircuits.QPrice.Nonarch

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits
open Layout (atom)

variable
  {S I K X Y : Type} [Field K] [Finite X] [Finite Y]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (p : Price W v)

variable [DecidableEq S]

/-- A unit price has the original width on each pair of sites. -/
private lemma unit_dist (a b : S) : (QPrice.ofUnitPrice p).dist a b = W {a,b} := by
  rw [QPrice.dist_eq]
  exact QPrice.ofPrice_width (v := v) p zero_le_one (by simp) (by simp)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
