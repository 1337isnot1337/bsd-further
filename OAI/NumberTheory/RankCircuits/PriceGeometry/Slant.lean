/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Cut
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior
import all OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Cut

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Real OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

public lemma vol_nonneg (X : Type) [Finite X] [Nonempty X] : 0 ≤ vol X :=
  log_nonneg (by exact_mod_cast Nat.card_pos (α:=X))

private lemma levelVol (Q b : ℕ) [Nonempty (Level Q b)] :
    vol (Level Q b) ≤ Q := by
  have h : (Nat.card (Level Q b) : ℝ) ≤ 2 ^ Q := by
    rw [Nat.card_eq_fintype_card, card_level]
    exact_mod_cast Nat.choose_le_two_pow Q b
  apply (log_le_log (by exact_mod_cast Nat.card_pos) h).trans
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity) (by
    exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))

variable {K X : Type} [Field K] {Q b : ℕ} (v : AbsoluteValue K ℝ) (e : X ≃ Fin Q)

private def plus : Cut v X (Level Q (b+1)) (Level Q (b+2)) :=
  ⟨fun i r k => create K (e i) k r,
    fun j t k => contract K (e j) t k,
    fun _ _ _ => v_create .., fun _ _ _ => v_contract ..⟩

private def minus : Cut v X (Level Q (b+1)) (Level Q b) :=
  ⟨fun i t k => create K (e i) t k,
    fun j r k => contract K (e j) k r,
    fun _ _ _ => v_create .., fun _ _ _ => v_contract ..⟩

private lemma plus_entry (i j : X) (r t : Level Q (b+1)) :
    (plus v e).eval ((i,j),r,t) =
      (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t r := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private lemma minus_entry (i j : X) (r t : Level Q (b+1)) :
    ((minus v e).eval ∘ flipY) ((i,j),r,t) =
      (create (b:=b) K (e i) * contract (b:=b) K (e j)) t r := rfl

private lemma cut_sum :
    (plus (b:=b) v e).eval + (minus v e).eval ∘ flipY = tmul (wire X K) (wire _ K) := by
  funext ⟨⟨i,j⟩,r,t⟩
  rw [Pi.add_apply, plus_entry, minus_entry, ← Matrix.add_apply, anticommutator]
  by_cases h : i = j
  · simp [h, Matrix.one_apply, wire, eq_comm]
  · simp [h, wire]

end OAI.NumberTheory.RankCircuits.Geo
