/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Op

/-!
# Matrix tensor products

The weighted column bound of a tensor product factors by columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft soft_zero soft_add_const)
open scoped Classical Kronecker

variable {K X Y X' Y' : Type} [Field K] [Finite X] [Finite X']

lemma mv_kron (A : Matrix Y X K) (B : Matrix Y' X' K) (T) (i) :
    mv (A ⊗ₖ B) T i =
      mv A (fun x => mv B (fun x' => T (x, x')) i.2) i.1 := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  simp_rw [mv_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    mul_assoc, ← Finset.mul_sum]

lemma mv_kron_tmul (A : Matrix Y X K) (B : Matrix Y' X' K) (T) (T') :
    mv (A ⊗ₖ B) (tmul T T') = tmul (mv A T) (mv B T') := by
  ext i
  rw [mv_kron]
  change mv A (fun x => mv B (T x • T') i.2) i.1 = mv A T i.1 * mv B T' i.2
  simp_rw [mv_smul, Pi.smul_apply, smul_eq_mul]
  simpa only [Pi.smul_def, smul_eq_mul, mul_comm] using
    congrFun (mv_smul A (mv B T' i.2) T) i.1

/-- Sum of scores, on product. -/
def pairScore {X Y : Type} (s : X → ℝ) (t : Y → ℝ) : X × Y → ℝ := fun i => s i.1 + t i.2

lemma pairScore_zero (X Y : Type) :
    pairScore (0 : X → ℝ) (0 : Y → ℝ) = 0 := by ext; simp [pairScore]

omit [Finite X] in
/-- Independent scores add under the soft maximum, including at width zero. -/
private lemma soft_prod_add [Fintype X] [Fintype Y] (w : ℝ) (f : X → WithBot ℝ)
    (g : Y → WithBot ℝ) :
    soft w f + soft w g = soft w (fun p : X × Y => f p.1 + g p.2) := by
  rw [soft_prod]
  simp_rw [soft_const_add, soft_add_const]

private lemma neg_coe_add_le_iff (r : ℝ) (a b : WithBot ℝ) :
    ↑(-r) + a ≤ b ↔ a ≤ ↑r + b := by
  rw [← WithBot.add_le_add_iff_left (WithBot.coe_ne_bot (a := r)),
    ← add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, zero_add]

namespace Tariff

variable (C : Tariff K) [Finite Y] [Finite Y']

lemma marks_tmul (s : X → ℝ) (t : Y → ℝ) (T U) :
    C.marks (pairScore s t) (tmul T U) = C.marks s T + C.marks t U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [marks_eq, marks_eq, marks_eq, soft_prod_add]
  refine soft_congr fun p => ?_
  rw [tmul_apply, scalar_mul, pairScore, WithBot.coe_add, add_add_add_comm]

omit [Finite X] [Finite Y] in
/-- Take the supremum of the marked column masses minus their input scores.
With no columns the toll is `⊥`. -/
lemma toll_eq [Fintype X] (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) :
    C.columnToll s t A = soft 0 (fun x => ↑(-s x) + C.marks t (fun y => A y x)) := by
  refine eq_of_forall_ge_iff fun b => ?_
  simp only [toll_le_iff, soft_zero, Finset.sup_le_iff, Finset.mem_univ, forall_true_left,
    neg_coe_add_le_iff]

omit [Finite Y] in
lemma toll_add_le {s : X → ℝ} {t : Y → ℝ} {A : Matrix Y X K} {a b}
    (h : ∀ x, C.marks t (fun y => A y x) + a ≤ ↑(s x) + b) :
    C.columnToll s t A + a ≤ b := by
  let := Fintype.ofFinite X
  rw [toll_eq, ← soft_add_const, soft_zero]
  refine Finset.sup_le fun x _ => ?_
  rw [add_assoc, neg_coe_add_le_iff]
  exact h x

lemma toll_kron (s : X → ℝ) (t : Y → ℝ) (s' : X' → ℝ) (t' : Y' → ℝ)
    (A : Matrix Y X K) (B : Matrix Y' X' K) :
    C.columnToll (pairScore s s') (pairScore t t') (A ⊗ₖ B) =
      C.columnToll s t A + C.columnToll s' t' B := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [toll_eq, toll_eq, toll_eq, soft_prod_add]
  refine soft_congr fun x => ?_
  change _ + C.marks _ (tmul (fun y => A y x.1) (fun y => B y x.2)) = _
  rw [marks_tmul, pairScore, neg_add, WithBot.coe_add, add_add_add_comm]

lemma feeOp_kron (A : Matrix Y X K) (B : Matrix Y' X' K) :
    C.columnFee (A ⊗ₖ B) ≤ C.columnFee A + C.columnFee B := by
  simpa only [feeOp_eq, pairScore_zero] using (C.toll_kron 0 0 0 0 A B).le

lemma feeOp_kron_one [DecidableEq X'] (A : Matrix Y X K) :
    C.columnFee (A ⊗ₖ (1 : Matrix X' X' K)) ≤ C.columnFee A :=
  (C.feeOp_kron ..).trans (add_le_of_nonpos_right (C.feeOp_one))

end Tariff

end OAI.NumberTheory.HeckeWeil.T
