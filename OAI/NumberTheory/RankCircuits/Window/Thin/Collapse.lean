/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.RankCircuits.Window.Thin.Spacing
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Finset


variable {ι : Type*}

def off (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ) : ℝ :=
  ∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2

end OAI.NumberTheory.RankCircuits.Window
