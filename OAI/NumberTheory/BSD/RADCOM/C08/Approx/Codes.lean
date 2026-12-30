/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Lab
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.CutFacts
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsLength
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Equal cells and MDS codes
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

namespace Codes

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

private abbrev Mat (I : Type) := Matrix I I ℚ

private def cell (i : I) : Mat I := Matrix.single i i 1

private lemma cells_meas : CompleteOrthogonalIdempotents (cell (I := I)) :=
  ⟨⟨fun i => show cell i * cell i = cell i by
      rw [cell, Matrix.single_mul_single_same, one_mul],
      fun _ _ h => Matrix.single_mul_single_of_ne _ _ _ _ h _⟩,
    Matrix.sum_single_one⟩

private def block (s : Finset I) := ∑ i ∈ s, cell i

private lemma decode (x : I ↪ ℚ) (s : Finset I) (card : s.card = b) :
    let V : Matrix I (Fin b) ℚ := Matrix.of fun i j => x i ^ j.val
    ∃ Q : Matrix (Fin b) I ℚ, Q * V = 1 ∧
      let c := V * Q
      c * block s = c ∧ block s * c = block s := by
  intro V
  let p := Fintype.equivFinOfCardEq (α := ↥s) (by simpa using card)
  let e := p.symm.toEmbedding.trans (Function.Embedding.subtype _)
  -- Restriction and extension by zero split the diagonal projection onto s.
  let P := (1 : Mat I).submatrix e id
  let R := (1 : Mat I).submatrix id e
  have pr : P * R = 1 := by
    rw [show P * R = R.submatrix e id from Matrix.one_submatrix_mul e (.refl I) R]
    exact Matrix.submatrix_one_embedding e
  have rp : R * P = block s := by
    ext i j
    rw [Matrix.mul_apply, block, Matrix.sum_apply, ← sum_attach s, attach_eq_univ]
    refine Fintype.sum_equiv p.symm _ _ fun k => ?_
    change (1 : Mat I) i (e k) * (1 : Mat I) (e k) j = cell (e k) i j
    by_cases h : e k = i
    · simp [h, cell, Matrix.one_apply, Matrix.single]
    · simp [h, Ne.symm h, cell, Matrix.one_apply, Matrix.single]
  have mv : P * V = Matrix.vandermonde (x ∘ e) := Matrix.one_submatrix_mul e (.refl I) V
  have unit : IsUnit (P * V).det := by
    rw [mv, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (x.injective.comp e.injective)
  refine ⟨(P * V)⁻¹ * P, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ unit]
  · rw [← rp, Matrix.mul_assoc, Matrix.mul_assoc _ P, ← Matrix.mul_assoc P, pr, Matrix.one_mul]
  · rw [← rp, Matrix.mul_assoc R, ← Matrix.mul_assoc P, ← Matrix.mul_assoc (P * V),
      Matrix.mul_nonsing_inv _ unit, Matrix.one_mul]

variable {R : Type*} [Ring R] [Lab R] (p : Mat I →+* R)

private lemma rank_block (s : Finset I) :
    rk (p (block s)) = ∑ i ∈ s, rk (p (cell i)) := by
  rw [block, map_sum]
  simpa using rk_sum_blocks s (cells_meas.map p).toOrthogonalIdempotents
    (fun _ => 1) (fun _ => Commute.one_right _)

private lemma rank_cell (i) : rk (p (cell i)) = (Fintype.card I : ℝ)⁻¹ := by
  have le (j k) : rk (p (cell j)) ≤ rk (p (cell k)) := by
    have e : cell j = Matrix.single j k 1 * cell k * Matrix.single k j 1 := by
      simp [cell, Matrix.single_mul_single_same]
    rw [e, map_mul, map_mul]
    exact (Lab.mul_le_l ..).trans (Lab.mul_le_r ..)
  have t := rank_block p univ
  rw [block, cells_meas.complete, map_one, Lab.rk_one,
    sum_congr rfl (fun j _ => le_antisymm (le j i) (le i j)),
    sum_const, card_univ, nsmul_eq_mul] at t
  exact eq_inv_of_mul_eq_one_right t.symm

private def cells (k : ℕ) (h : ∀ m, On {k} (p m)) : Cells R I k :=
  ⟨_, cells_meas.map p, fun _ => h _, rank_cell p⟩

private lemma code {t : ℕ} (p : Mat (Fin t) →+* R) (k : ℕ)
    (h : ∀ m, On {k} (p m)) (le : b ≤ t) : Nonempty (Code R t b k) := by
  let x : Fin t ↪ ℚ := ⟨fun i => i.val, fun _ _ e => Fin.ext (Nat.cast_injective e)⟩
  obtain ⟨s, -, card⟩ := exists_subset_card_eq (by simpa using le : b ≤ (univ : Finset (Fin t)).card)
  let V : Matrix (Fin t) (Fin b) ℚ := Matrix.of fun i j => x i ^ j.val
  obtain ⟨Q, q, cp, pc⟩ := decode x s card
  let C := V * Q
  change C * _ = C at cp
  change _ * C = _ at pc
  change Q * V = 1 at q
  refine ⟨cells p k h, p C, h C, IsIdempotentElem.map ?_ p, ?_, ?_⟩
  · unfold IsIdempotentElem C
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, q, Matrix.one_mul]
  · trans rk (p (block s))
    · apply le_antisymm
      · rw [← cp, map_mul]; exact Lab.mul_le_r ..
      · rw [← pc, map_mul]; exact Lab.mul_le_r ..
    rw [rank_block]
    simp [rank_cell,card,div_eq_mul_inv]
  · intro u hu f cf hf
    obtain ⟨w, sub, cw⟩ := exists_subset_card_eq hu
    obtain ⟨P, r, dp, -⟩ := decode x w cw
    change P * V = 1 at r
    let D := V * P
    change D * _ = D at dp
    have dc : D * C = C := by
      unfold D C
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, r, Matrix.one_mul]
    have z : p (block w) * f = 0 := by
      rw [block, map_sum, sum_mul]
      exact sum_eq_zero fun j hj => hf j (sub hj)
    rw [← cf, ← dc, map_mul, mul_assoc, cf, ← dp, map_mul, mul_assoc, z, mul_zero]

end Codes

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

private def stackRing (X : C.Ob) (I : Type) [Fintype I] [DecidableEq I]
    : Matrix I I X.End →+* (X.cols I).End where
  toFun M := ⟨X.opMat M, X.opMat_on _⟩
  map_one' := Hom.ext (X.opMat_one)
  map_mul' M N := Hom.ext (X.opMat_mul M N)
  map_zero' := Hom.ext (Stack.opMat_zero ..)
  map_add' _ _ := Hom.ext (Stack.opMat_add ..)

variable [C.Ab] [C.ProductLength] [C.Ranked] [Ready C]

private lemma matrix (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (i : ℕ) :
    ∃ p : Matrix I I ℚ →+* Cyl C, ∀ m, Lab.On {i} (p m) := by
  let X := (1 : C.Ob)
  obtain ⟨h⟩ := (Ready.rational (C := C))
  have pos : 0 < (X.cols I).rk := by
    rw [rk_cols, rk_one, mul_one]
    exact Nat.cast_pos.mpr Nat.card_pos
  let v := Word.single (C := C) ⟨i, 0, X.cols I, pos⟩
  exact ⟨v.cyl.comp ((stackRing X I).comp h.mapMatrix),
    fun _ => v.on_cyl (by simp [v, Word.colors]) _⟩

public instance : HasCodes (Cyl C) where
  cells I _ _ i := by
    obtain ⟨p, h⟩ := matrix (C := C) I i
    exact ⟨Codes.cells p i h⟩
  code {t _} i pos le := by
    let : NeZero t := ⟨pos.ne'⟩
    obtain ⟨p, h⟩ := matrix (C := C) (Fin t) i
    exact Codes.code p i h le

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
