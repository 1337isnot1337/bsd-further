module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.FourPoint
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic.LinearCombination

/-! # Exchange the apices to reverse the determinant polynomial -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound

open Matrix Finset Site
open scoped Classical

variable {R : Type} [CommRing R] {k d : ℕ}

def flip : Site → Site | A => B | B => A | X => X | Y => Y

def scale (u : R) (l i : ℕ) : Site → R
  | A | B => (-u ^ 4) ^ (i + l)
  | X => u ^ (4 * i + (3 - 2 * l))
  | Y => u ^ (4 * i + (1 + 2 * l))

private theorem symmetry {u v : R} (h : u * v = 1) (i j : ℕ) (s t : Site) :
    entry u i j s t = scale u 1 i s * (scale u 0 j t * entry v i j (flip s) (flip t)) := by
  have inv (n : ℕ) : u ^ n * v ^ n = 1 := by rw [← mul_pow, h, one_pow]
  have e : 1 - u ^ 4 = -u ^ 4 * (1 - v ^ 4) := by linear_combination -(inv 4)
  have f : (C i j : R) = (-1 : R) ^ i * (-1) ^ j * (C j i : R) := by
    simp only [C, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      add_comm j i, ← Nat.choose_symm_add (a := i) (b := j)]
    rw [← mul_assoc, mul_assoc ((-1 : R) ^ i), ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
  have cancel (n : ℕ) (x y : R) : u ^ n * (x * (y * v ^ n)) = x * y := by
    rw [← mul_assoc x, mul_left_comm, inv, mul_one]
  have cancel' (n : ℕ) (x y : R) : x * (u ^ n * (y * v ^ n)) = x * y := by
    rw [mul_left_comm (u ^ n), inv, mul_one]
  have hC : (-u ^ 4) ^ (i + 1) * (-u ^ 4) ^ j =
      -((-1 : R) ^ i * (-1) ^ j * (u ^ (4 * i + 3) * u ^ (4 * j + 1))) := by
    rw [pow_succ, neg_pow, neg_pow]
    ring
  cases s <;> cases t <;> simp [entry, scale, flip]
  all_goals try (rw [e, mul_pow]; first | ring1 | (rw [cancel]; ac_rfl) | (rw [cancel']; ac_rfl))
  · rw [← mul_assoc, hC, f]
    linear_combination -((-1 : R) ^ i * (-1) ^ j * C j i * u ^ (4 * j + 1)) * inv (4 * i + 3)
  · by_cases h : i = j <;> simp [δ, h, inv]
  · have g : (C j i : R) = (-1 : R) ^ i * (-1) ^ j * (C i j : R) := by
      rw [f, ← mul_assoc, mul_mul_mul_comm, ← mul_pow, ← mul_pow, neg_mul_neg]
      simp
    rw [← mul_assoc, hC, g]
    linear_combination ((-1 : R) ^ i * (-1) ^ j * C i j * u ^ (4 * i + 3)) * inv (4 * j + 1)
  · by_cases h : i = j <;> simp [δ, h, inv]

def exchange : Equiv.Perm (Slots k d) :=
  let f : Slots k d → Slots k d :=
    Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
      (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
  have inv : Function.Involutive f := by rintro ((i|i)|(i|i)) <;> rfl
  inv.toPerm

private theorem product (u : R) (a b : Pair k) (x y : Pair d) :
    (∏ i, scale u 1 (mode a.1 b.1 x.1 y.1 i) (site i)) *
    (∏ i, scale u 0 (mode a.2 b.2 x.2 y.2 i) (site i)) =
    (-1 : R) ^ (power a + power b) *
      u ^ (4 * (power a + power b + power x + power y)) := by
  simp only [Fintype.prod_sum_type, mode, site, Sum.elim_inl, Sum.elim_inr, scale,
    Finset.prod_pow_eq_pow_sum, power, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, add_zero]
  conv_lhs =>
    lhs; rw [mul_mul_mul_comm]
  conv_lhs =>
    rhs; rw [mul_mul_mul_comm]
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
    neg_pow, ← pow_mul, mul_assoc, ← pow_add]
  congr 2 <;> omega


theorem reversed {u v : R} (h : u * v = 1) (a b : Pair k) (x y : Pair d) :
    (M u a b x y).det = (-1 : R) ^ (power a + power b) *
      u ^ (4 * (power a + power b + power x + power y)) * (M v b a x y).det := by
  have e : M u a b x y =
      Matrix.of fun i j => scale u 1 (mode a.1 b.1 x.1 y.1 i) (site i) *
        (scale u 0 (mode a.2 b.2 x.2 y.2 j) (site j) *
          (M v b a x y).submatrix exchange exchange i j) := by
    ext i j
    rw [M, of_apply, symmetry h]
    rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;> rfl
  rw [e, det_scale, product, det_submatrix_equiv_self]

/-- Padding on one side. It makes the reciprocal degree independent of the
labels, without changing evaluation at one or mixing the two sides. -/
def pad (K : ℕ) (a : Pair k) (x : Pair d) := 4 * (K - (power a + power x))

def Q (K : ℕ) (u : R) (a b : Pair k) (x y : Pair d) :=
  u ^ K * (M u a b x y).det

theorem map_Q {S : Type} [CommRing S] (φ : R →+* S) (K : ℕ) (u : R)
    (a b : Pair k) (x y : Pair d) :
    φ (Q K u a b x y) = Q K (φ u) a b x y := by
  rw [Q, Q, map_mul, map_pow, RingHom.map_det]
  congr 2
  ext i j
  simp only [M, of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  cases site i <;> cases site j <;> simp [entry]

open LaurentPolynomial
open Polynomial (eval X evalRingHom toLaurent)

/-- Sum of the first t coefficients of a polynomial. -/
def low (t : ℕ) (p : Polynomial ℤ) := ∑ i ∈ range t, p.coeff i

private theorem split {t w : ℕ} (p q : Polynomial ℤ) (z : ℤ)
    (h : toLaurent p = LaurentPolynomial.C z * (T ((t + w : ℕ) : ℤ) * invert (toLaurent q))) :
    eval 1 p = low (t + 1) p + z * low w q := by
  have nat (f : Polynomial ℤ) (n : ℕ) : (toLaurent f).coeff n = f.coeff n := by
    rw [coeff_toLaurent]
    exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n
  have co (i : ℕ) : p.coeff i = z * (toLaurent q).coeff (↑(t + w : ℕ) - i) := by
    rw [← nat, h]
    change (AddMonoidAlgebra.single 0 z * (AddMonoidAlgebra.single (↑(t + w : ℕ) : ℤ) 1 *
      invert (toLaurent q))).coeff i = _
    simp only [AddMonoidAlgebra.coeff_single_mul_apply, invert_apply,
      neg_zero, zero_add, one_mul, neg_add, neg_neg, sub_eq_add_neg]
  have bound : p.natDegree ≤ t + w := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [co, coeff_toLaurent, Finsupp.mapDomain_of_not_mem_image_support, mul_zero]
    rintro ⟨j, _, hj⟩
    change (j : ℤ) = ↑(t + w : ℕ) - i at hj
    omega
  rw [Polynomial.eval_eq_sum_range' (show p.natDegree < t + 1 + w by omega), sum_range_add,
    low, low, ← sum_range_reflect q.coeff w, mul_sum]
  simp only [one_pow, mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [co, show (↑(t + w : ℕ) : ℤ) - ↑(t + 1 + i) = ↑(w - 1 - i : ℕ) by simp at hi; omega, nat]

/-- Split at degree t. After exchanging the apices the remaining degrees
are precisely the first w degrees of the reciprocal polynomial. -/
theorem split_Q {t w K : ℕ} (htw : t + w = 8 * K) (a b : Pair k) (x y : Pair d)
    (hmax : max (power a) (power b) + max (power x) (power y) ≤ K) :
    (M (1 : ℤ) a b x y).det = low (t + 1) (Q (pad K a x) Polynomial.X a b x y) +
      (-1) ^ (power a + power b) * low w (Q (pad K b y) Polynomial.X b a x y) := by
  have inv : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by rw [← T_add]; simp
  have e : (M (1 : ℤ) a b x y).det = eval 1 (Q (pad K a x) Polynomial.X a b x y) := by
    change _ = evalRingHom _ _
    rw [map_Q]
    simp [Q]
  rw [e]
  apply split
  have hflip : invert (Q (pad K b y) (T 1 : LaurentPolynomial ℤ) b a x y) =
      Q (pad K b y) (invert (T 1)) b a x y :=
    map_Q (invert (R := ℤ)).toAlgHom.toRingHom _ _ _ _ _ _
  rw [map_Q, map_Q, Polynomial.toLaurent_X, hflip, invert_T, Q, Q, reversed inv]
  simp only [map_pow, map_neg, map_one, T_pow, ← mul_assoc]
  rw [mul_right_comm _ ((-1 : LaurentPolynomial ℤ) ^ _), ← T_add, mul_comm (T _),
    mul_assoc ((-1 : LaurentPolynomial ℤ) ^ _) (T _) (T _), ← T_add]
  congr 3
  unfold pad
  simp only [mul_one, mul_neg_one]
  omega

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
