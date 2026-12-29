/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Glaze.Lantern
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real Classical
open scoped Matrix

variable {I K : Type*} [Fintype I] [RCLike K]

/-- A matrix factors through its rank many coordinates without large factors. -/
lemma compress {h : ℝ} (hp : 0 ≤ h) (dim : (Nat.card I : ℝ) ≤ exp h) (M : Matrix I I K)
    (hm : ∀ i j, ‖M i j‖ ≤ exp h) :
    ∃ (U V : Matrix I I K) (t : Finset I),
      Guard (h+h+h) U ∧ Guard (h+h+h) V ∧
      (∀ i j, i ∉ t → V i j = 0) ∧ t.card = M.rank ∧ M = U*V := by
  let W := (Matrix.toLpLin 2 2 M).range
  have hr : M.rank = Module.finrank K W := by
    unfold W
    rw [Matrix.toLpLin_eq_toLin]
    exact M.rank_eq_finrank_range_toLin _ _
  obtain ⟨t,-,ht⟩ := Finset.le_card_iff_exists_subset_card.mp
    (by simpa using M.rank_le_card_width : M.rank ≤ (Finset.univ (α := I)).card)
  let b := (stdOrthonormalBasis K W).reindex
    (Fintype.equivOfCardEq (by simpa [hr] using ht.symm) : Fin _ ≃ t)
  let x (j : I) : W := ⟨WithLp.toLp 2 (M.col j), by
    refine ⟨WithLp.toLp 2 (Pi.single j 1), ?_⟩
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_single_one]⟩
  -- Extend the orthonormal basis and the column coordinates by zero off t.
  let U := Matrix.of fun i k => if p : k ∈ t then (b ⟨k,p⟩).val i else 0
  let V := Matrix.of fun k j => if p : k ∈ t then b.repr (x j) ⟨k,p⟩ else 0
  refine ⟨U, V, t, (Guard.dense (u := 0) ?_ le_rfl dim).mono (by linarith),
    Guard.dense ?_ (add_nonneg hp hp) dim, fun k j hk => by simp [V, hk], ht, ?_⟩
  · intro i k
    simp only [U, Matrix.of_apply, exp_zero]
    split
    · rename_i p
      exact (PiLp.norm_apply_le _ _).trans (b.orthonormal.norm_eq_one ⟨k,p⟩).le
    · simp
  · intro k j
    simp only [V, Matrix.of_apply]
    split
    · refine (PiLp.norm_apply_le _ _).trans ?_
      rw [b.repr.norm_map]
      change ‖(x j).val‖ ≤ _
      rw [EuclideanSpace.norm_eq, exp_add]
      refine le_trans (b := ∑ i, ‖M i j‖)
        (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),
          Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)⟩) ?_
      refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hm i j)).trans ?_
      simpa [nsmul_eq_mul, Nat.card_eq_fintype_card] using
        mul_le_mul_of_nonneg_right dim (exp_pos h).le
    · simpa using (exp_pos (h+h)).le
  · ext i j
    have repr : ∑ k : t, b.repr (x j) k * (b k).val i = M i j := by
      change _ = (x j).val i
      conv_rhs => rw [← b.sum_repr (x j)]
      simp [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Matrix.mul_apply, ← repr, Finset.univ_eq_attach, Finset.sum_attach_eq_sum_dite]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ t <;> simp [U, V, hk, mul_comm]

/-- Convert arbitrary low-rank residual to a lantern. -/
lemma lantern_of_rank {h δ ε : ℝ} {S : I → I → Prop} (hp : 0 ≤ h)
    (dim : (Nat.card I : ℝ) ≤ exp h) {A B R : Matrix I I K}
    (a : Guard h A) (b : Guard h B) (r : ∀ i j, ‖R i j‖ ≤ exp h)
    (supp : ∀ i j, ¬ S i j → B i j = 0)
    (rank : (R.rank : ℝ) ≤ δ * Nat.card I)
    (err : ∀ i j, ‖(A-B-R) i j‖ ≤ exp ε) : Lantern (h+h+h) δ ε S A := by
  obtain ⟨U,V,t,u,v,z,c,e⟩ := compress hp dim R r
  have h3 : h ≤ h+h+h := by linarith
  refine ⟨a.mono h3,B,U,V,t,b.mono h3,u,v,supp,z, c.symm ▸ rank,?_⟩
  intro i j; rw [tsum_fintype, ← Matrix.mul_apply, ← e]
  exact err i j

end OAI.NumberTheory.RankCircuits.Glaze
