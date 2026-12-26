/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Glaze.Ripple

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real Classical
variable {I C J D K : Type*} [Fintype I] [Fintype J] [Fintype D] [RCLike K]
variable (bin : I → J) (label : J → C) (bad : Finset I) (A : Matrix I I K)

lemma bin_rank {ε : ℝ}
    (apx : ∀ j, ∃ (u v : D → I → K),
       ∀ i k, bin i = j → i ∉ bad → label j ≠ label (bin k) →
         ‖A i k - ∑ d, u d i * v d k‖ ≤ exp ε) :
    ∃ B R : Matrix I I K,
      (∀ i k, B i k = 0 ∨ B i k = A i k) ∧
      (∀ i k, label (bin i) ≠ label (bin k) → B i k = 0) ∧
      Noise ε (A-B-R) ∧ R.rank ≤ bad.card + Nat.card J * Nat.card D := by
  choose u v hu using apx
  let B := Matrix.of fun i k => if label (bin i) = label (bin k) then A i k else 0
  -- Keep exceptional rows exactly. Each other row uses only its own bin's vectors.
  let row (j : J) (d : D) (k : I) := if label j = label (bin k) then 0 else v j d k
  let R : Matrix I I K := Matrix.of fun i =>
    if i ∈ bad then (A-B).row i else ∑ d, u (bin i) d i • row (bin i) d
  refine ⟨B, R, ?_, fun i k h => by simp [B, h], ?_, ?_⟩
  · intro i k
    simp only [B, Matrix.of_apply]
    split
    · exact Or.inr rfl
    exact Or.inl rfl
  · intro i k
    by_cases h : i ∈ bad
    · simp [R, h, Matrix.row, (exp_pos ε).le]
    by_cases e : label (bin i) = label (bin k)
    · simp [R, h, Finset.sum_apply, row, B, e, (exp_pos ε).le]
    simpa [R, h, Finset.sum_apply, row, B, e] using hu (bin i) i k rfl h e
  · let generators : bad ⊕ J × D → I → K :=
      Sum.elim (fun i => (A-B).row i) (fun jd => row jd.1 jd.2)
    rw [Matrix.rank_eq_finrank_span_row]
    refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans
      ((finrank_range_le_card (R := K) generators).trans ?_)
    · rintro _ ⟨i, rfl⟩
      simp only [R, Matrix.of_row]
      split
      · rename_i h
        exact Submodule.subset_span ⟨Sum.inl ⟨i, h⟩, rfl⟩
      exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr (bin i, d), rfl⟩)
    · simp [Nat.card_eq_fintype_card]

end OAI.NumberTheory.RankCircuits.Glaze
