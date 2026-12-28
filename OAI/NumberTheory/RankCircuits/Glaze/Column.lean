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
  let U := Matrix.of fun i k => if p : k ∈ t then (b ⟨k,p⟩).val i else 0
  -- The nonzero columns of U form an orthonormal basis of the column space.
  -- Its adjoint reads off coordinates, so the second factor is Uᴴ * M.
  have unit (i k : I) : ‖U i k‖ ≤ exp 0 := by
    rw [exp_zero]
    simp only [U, Matrix.of_apply]
    split
    · rename_i p
      refine (PiLp.norm_apply_le _ _).trans ?_
      exact (b.orthonormal.norm_eq_one ⟨k, p⟩).le
    · simp
  have adjoint : Guard h Uᴴ := by
    rw [← zero_add h]
    refine Guard.dense (fun k i => ?_) le_rfl dim
    rw [Matrix.conjTranspose_apply, norm_star]
    exact unit i k
  have coords (k : t) (j : I) : (Uᴴ * M) k.val j = b.repr (x j) k := by
    have row : Uᴴ k.val = star (WithLp.ofLp (b k).val) := by
      funext i
      simp [U, k.prop]
    rw [Matrix.mul_apply', row, b.repr_apply_apply, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ (M.col j)
  have zero (k j : I) (hk : k ∉ t) : (Uᴴ * M) k j = 0 := by
    simp [Matrix.mul_apply, U, hk]
  refine ⟨U, Uᴴ * M, t, (Guard.dense unit le_rfl dim).mono (by linarith), ?_, zero, ht, ?_⟩
  · rw [add_assoc]
    exact adjoint.mul (Guard.dense hm hp dim)
  · ext i j
    have outside (k : I) (_ : k ∈ Finset.univ) (hk : k ∉ t) : U i k * (Uᴴ * M) k j = 0 := by
      rw [zero k j hk, mul_zero]
    rw [Matrix.mul_apply, ← Finset.sum_subset t.subset_univ outside, ← Finset.sum_coe_sort]
    change (x j).val i = _
    conv_lhs => rw [← b.sum_repr (x j)]
    simp only [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coords]
    simp [U, k.prop, mul_comm]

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
