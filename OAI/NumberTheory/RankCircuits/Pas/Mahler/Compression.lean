/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Bounds
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Twin

namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

variable {R : Type*} [Ring R] {m : ℕ}

@[expose]
public def twistDefect (n : ℕ) (L M : ℤ → R) (t : ℤ) : Matrix (Fin n) (Fin n) R :=
  diagonal (fun i : Fin n => M (i + t)) * icast R (shiftM n t) * diagonal (fun i : Fin n => L i)
    - icast R (shiftM n t)

namespace Compression

/-- This weight vanishes on the second half. -/
def g (m : ℕ) (x : ℤ) := Ring.choose (x - (m : ℤ)) m

lemma g_snd (i : Fin m) : g m (sndRow i) = 0 := by
  rw [g, val_sndRow, Nat.cast_add, add_sub_cancel_left, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt i.isLt, Nat.cast_zero]

lemma g_dvd (i : Fin m) : g m i ∣ denom (2*m) :=
  choose_dvd_denom (.inl (by omega)) (by omega)

variable {L M : ℤ → R}

/-- The defect kills samples of any Mahler polynomial of degree less than `m`. -/
lemma defect_low (hL : IsMahler (m + 1) L) (hinv : ∀ x, M x * L x = 1)
    (t : ℤ) (i : Fin (2 * m)) {f : ℤ → R} (hf : IsMahler m f) :
    ∑ k : Fin (2 * m), twistDefect (2 * m) L M t i k * f k = 0 := by
  have hLf : IsMahler (2 * m) (fun x => L x * f x) := (hL.mul hf).mono (by omega)
  simp only [twistDefect, Matrix.sub_apply, mul_diagonal, diagonal_mul, icast_apply,
    shiftM_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hLf.interp_mul, (hf.mono (show m ≤ 2 * m by omega)).interp_mul,
    ← mul_assoc, hinv, one_mul, sub_self]

/-- Interpolating on the second half expresses its columns in terms of the first. -/
lemma defect_second (hL : IsMahler (m + 1) L) (hinv : ∀ x, M x * L x = 1)
    (t : ℤ) (i : Fin (2 * m)) (j : Fin m) :
    twistDefect (2 * m) L M t i (sndRow j) =
      -∑ k : Fin m, twistDefect (2 * m) L M t i (fstRow k) * (cardPoly j (k - (m : ℤ)) : R) := by
  have h := defect_low hL hinv t i (((isMahler_cardPoly j).shift (-(m : ℤ))).cast R)
  rw [sum_twin] at h
  simp [val_fstRow, val_sndRow, cardPoly_nat, ← sub_eq_add_neg] at h
  exact eq_neg_of_add_eq_zero_right h

lemma card_weight (j : Fin m) (y : ℤ) :
    cardPoly (fstRow j) y * g m j = g m y * cardPoly j y := by
  have hg : IsMahler (m+1) (g m) := (isMahler_choose m).shift (-(m:ℤ))
  have h : IsMahler (2*m) (fun x => g m x * cardPoly j x) :=
    (hg.mul (isMahler_cardPoly j)).mono (by omega)
  rw [← h.interp_int y, sum_twin]
  simp [val_fstRow, cardPoly_nat, g_snd]

def defectCol (L M : ℤ → R) (j : Fin m) (x : ℤ) : R := (cardPoly j x : R) * (M x * L j - 1)

lemma defect_apply (t : ℤ) (i j : Fin m) :
    twistDefect m L M t i j = defectCol L M j (i+t) := by
  rw [twistDefect, Matrix.sub_apply, mul_diagonal, diagonal_mul, icast_apply, shiftM_apply,
    defectCol, mul_sub, mul_one, ← (Int.cast_commute _ (M (i+t))).eq, mul_assoc]

lemma defectCol_interp (hM : IsMahler (m+1) M) (hinv : ∀ x, M x * L x = 1)
    (j : Fin m) (y : ℤ) :
    defectCol L M j y =
      ∑ k : Fin m, (cardPoly (sndRow k) y : R) * twistDefect m L M m k j := by
  have h : IsMahler (m+1) (fun x => M x * L j - 1) :=
    (hM.post (· * L j) (fun _ _ => add_mul ..)).sub ((IsMahler.const 1).mono (by omega))
  have hc : IsMahler (2*m) (defectCol L M j) :=
    (((isMahler_cardPoly j).cast R).mul h).mono (by omega)
  have hz (k : Fin m) : defectCol L M j (fstRow k) = 0 := by
    rw [defectCol, val_fstRow, cardPoly_nat]
    split
    · subst k; rw [hinv, sub_self, mul_zero]
    · simp
  rw [← hc.interp_mul y, sum_twin]
  simp [hz, defect_apply, val_sndRow, add_comm]

lemma defectCol_high (j : Fin m) (y : ℤ) :
    defectCol L M (fstRow j) y * (g m j : R) =
      (g m y : R) * defectCol L M j y := by
  rw [← (Int.cast_commute (g m j) _).eq, defectCol, defectCol, val_fstRow,
    ← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul,
    mul_comm (g m (j : ℤ)), card_weight]

def scatter (m : ℕ) (t : ℤ) : Matrix (Fin (2 * m)) (Fin m) ℤ :=
  of fun i k => g m (i + t) * cardPoly (sndRow k) (i + t)

/-- The weighted first columns are interpolated from the smaller defect. -/
lemma defect_first (hM : IsMahler (m + 1) M) (hinv : ∀ x, M x * L x = 1)
    (t : ℤ) (i : Fin (2 * m)) (j : Fin m) :
    twistDefect (2 * m) L M t i (fstRow j) * (g m j : R) =
      (icast R (scatter m t) * twistDefect m L M m) i j := by
  rw [defect_apply, defectCol_high, defectCol_interp hM hinv, Matrix.mul_apply]
  simp [Finset.mul_sum, scatter, icast_apply, mul_assoc]

/-- Subtract the interpolant through the second half from the first half. -/
def residualM (m : ℕ) : Matrix (Fin m) (Fin (2 * m)) ℤ := of fun i j =>
  let k := (twinEquiv m).symm j
  if k.1 then -cardPoly k.2 (i - (m : ℤ)) else if i = k.2 then 1 else 0

end Compression

open Compression

universe u

/-- Universal compression. `A` may depend on the shift; `B` need not. -/
public theorem twistDefect_compression (m : ℕ)
    : ∃ B : Matrix (Fin m) (Fin (2 * m)) ℤ, ∀ t : ℤ, ∃ A : Matrix (Fin (2 * m)) (Fin m) ℤ,
      ∀ {R : Type u} [Ring R] {L M : ℤ → R},
        IsMahler (m + 1) L → IsMahler (m + 1) M → (∀ x, M x * L x = 1)
          → denom (2 * m) • twistDefect (2 * m) L M t
            = icast R A * twistDefect m L M m * icast R B := by
  choose q hq using fun i : Fin m => g_dvd i
  let B := of fun i j => q i * residualM m i j
  refine ⟨B, fun t => ⟨scatter m t, ?_⟩⟩
  intro R _ L M hL hM hinv
  ext i j
  -- Clear the weight of each first-block column before recovering the second block.
  have clear (k : Fin m) :
      (icast R (scatter m t) * twistDefect m L M m) i k * (q k : R) =
        denom (2 * m) • twistDefect (2 * m) L M t i (fstRow k) := by
    rw [← defect_first hM hinv, mul_assoc, ← Int.cast_mul, ← hq k, zsmul_eq_mul,
      (Int.cast_commute _ _).eq]
  rw [Matrix.smul_apply, Matrix.mul_apply]
  simp only [B, icast_apply, of_apply, Int.cast_mul, ← mul_assoc, clear]
  induction j using twinCases with
  | h₁ j => simp [residualM, fstRow]
  | h₂ j =>
    rw [defect_second hL hinv]
    simp [residualM, sndRow, zsmul_eq_mul, Finset.mul_sum, mul_assoc]

end OAI.NumberTheory.RankCircuits.Pas
