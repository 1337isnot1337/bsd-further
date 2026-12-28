/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Splice

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo

variable {X Y : Type} [Fintype X]

public lemma Sparse.normSum [Fintype Y] {V : Quad X Y → ℂ} (h : Sparse V) :
    ∑ z, ‖V z‖ ≤ (Nat.card X : ℝ)^2 * (Nat.card Y : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Y)]
  rw [show (Nat.card X : ℝ)^2 * (Nat.card Y : ℝ) =
    ∑ _ : X × X, ∑ _ : Y, (1:ℝ) by simp [Nat.card_eq_fintype_card, sq]]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun r _ => ?_
  by_cases he : ∃ t, V (x,r,t) ≠ 0
  · obtain ⟨t,ht⟩ := he
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · rcases h.sign (x,r,t) with h' | h' | h' <;> simp [h']
    · exact fun u _ hne => norm_eq_zero.mpr (by
        by_contra h'
        exact hne (h.unique x r u t h' ht))
  push Not at he
  simp [he]

end OAI.NumberTheory.RankCircuits.Geo
