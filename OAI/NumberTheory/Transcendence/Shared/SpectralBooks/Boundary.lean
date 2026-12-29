/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.FourPoint

/-! # The value at the collision of the two apices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound

open Matrix Finset Fermion
open scoped Classical

variable {H E : ℕ}

abbrev Input (H : ℕ) := Label H × Label H

def listOf (i : Label H) := ⇑(i.val.orderEmbOfFin (label_arity i))
def data (a : Input H) : Pair (arity H) := (listOf a.1, listOf a.2)

theorem energy (i : Label H) : 2 * ∑ j, listOf i j + arity H = (level H).2 := by
  have e := label_weight i
  rw [weight_enumeration _ (label_arity i), sum_add_distrib, ← mul_sum] at e
  simpa [listOf] using e

theorem power_data (a : Input H) : power (data a) = (level H).2 := by
  have hl := energy a.1
  have hr := energy a.2
  simp [power, data, sum_add_distrib]
  omega

theorem power_le (a : Input H) : power (data a) ≤ H := by
  rw [power_data, ← label_weight a.1]
  exact Int.ofNat_le.mp (mem_states.mp (mem_filter.mp a.1.property).1)

def minor (f : ℕ → ℕ → ℤ) (i j : Label H) :=
  Matrix.of fun r s => f (listOf i r) (listOf j s)

private theorem delta_det (i j : Label H) :
    (minor δ i j).det = if i = j then 1 else 0 := by
  split
  · subst j
    have e : minor δ i i = 1 := by
      ext
      simp [minor, δ, listOf, one_apply]
    rw [e, det_one]
  · rename_i h
    have hn : ¬ i.val ⊆ j.val := fun h' => h (Subtype.ext
      (eq_of_subset_of_card_le h' (by rw [label_arity j, label_arity i])))
    obtain ⟨m, hm, hn⟩ := not_subset.mp hn
    change m ∈ (↑i.val : Set ℕ) at hm
    rw [← range_orderEmbOfFin _ (label_arity i)] at hm
    obtain ⟨r, rfl⟩ := hm
    apply det_eq_zero_of_row_eq_zero r
    intro s
    have ne : listOf i r ≠ listOf j s := fun e => hn
      (by change listOf i r ∈ j.val; rw [e]; exact j.val.orderEmbOfFin_mem _ _)
    simp [minor, δ, ne]

variable {k : ℕ}

/-- Differencing at one apex reduces the pairing to an upper triangular one. -/
def signed (i m : ℕ) : ℤ := (-1) ^ i * (i.choose m : ℤ)

open Polynomial (X coeff_X_pow_mul' coeff_X_add_one_pow finsetSum_coeff coeff_mul_natCast
  coeff_C_mul) in
private theorem shifted (i j : ℕ) :
    ∑ m ∈ range (i + 1), signed i m * C m j = P j i := by
  -- Compute the coefficient of X^j in ((X + 1) - 1)^i (X + 1)^j in two ways.
  have h : (((X + 1) - 1) ^ i * (X + 1) ^ j : Polynomial ℤ).coeff j = P j i := by
    rw [add_sub_cancel_right, coeff_X_pow_mul', coeff_X_add_one_pow, P]
    split_ifs with hij
    · rw [Nat.choose_symm hij]
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hij), Nat.cast_zero]
  have sign (n : ℕ) : (-1 : Polynomial ℤ) ^ n = Polynomial.C ((-1 : ℤ) ^ n) := by simp
  rw [← h, sub_pow, sum_mul, finsetSum_coeff]
  apply sum_congr rfl
  intro m _
  rw [one_pow, mul_one, mul_right_comm _ (↑(i.choose m) : Polynomial ℤ), coeff_mul_natCast,
    mul_assoc, ← pow_add, sign, coeff_C_mul, coeff_X_add_one_pow, ← Nat.choose_symm_add,
    pow_add, signed, C]
  ac_rfl

def choices (a : Fin k → ℕ) := Fintype.piFinset (fun i => range (a i + 1))

def kernel (f : ℕ → ℕ → ℤ) (a b : Fin k → ℕ) :=
  (Matrix.of fun i j => f (a i) (b j)).det

def coeffs (c : ℕ → ℕ → ℤ) (a s : Fin k → ℕ) := ∏ i, c (a i) (s i)

/-- In a fixed shell any componentwise inequality of modes is an equality.
Consequently the triangular pairing acts as the identity. -/
theorem differences (a b : Label H) :
    ∑ s ∈ choices (listOf a), coeffs signed (listOf a) s * kernel C s (listOf b) =
      if a = b then 1 else 0 := by
  rw [← delta_det, ← det_transpose]
  simp only [choices, coeffs, kernel, ← det_transpose (Matrix.of _), det_apply', transpose_apply,
    minor, of_apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  have e : ∏ i, δ (listOf a i) (listOf b (σ i)) = ∏ i, P (listOf b (σ i)) (listOf a i) := by
    by_cases h : ∀ i ∈ univ, listOf a i ≤ listOf b (σ i)
    · have eq : ∑ i, listOf a i = ∑ i, listOf b (σ i) := by
        rw [Equiv.sum_comp]
        have ha := energy a
        have hb := energy b
        omega
      exact prod_congr rfl fun i hi => by simp [δ, P, (sum_eq_sum_iff_of_le h).mp eq i hi]
    push Not at h
    obtain ⟨i, hi, hlt⟩ := h
    rw [prod_eq_zero hi (by simp [δ, hlt.ne']),
      prod_eq_zero hi (by simp [P, hlt, Nat.choose_eq_zero_of_lt])]
  rw [e]
  simp_rw [← shifted, prod_univ_sum (κ := fun _ => ℕ), mul_sum]
  exact sum_congr rfl fun _ _ => by rw [prod_mul_distrib, mul_left_comm]

def options (a : Pair k) := choices a.1 ×ˢ choices a.2

def transform (c : ℕ → ℕ → ℤ) (a s : Pair k) := coeffs c a.1 s.1 * coeffs c a.2 s.2

def form (a b : Pair k) := kernel C a.1 b.1 * kernel C a.2 b.2

theorem within {a : Input H} {s : Pair (arity H)} (h : s ∈ options (data a)) :
    power s ≤ H := by
  refine le_trans ?_ (power_le a)
  obtain ⟨hl, hr⟩ := mem_product.mp h
  have l := Fintype.mem_piFinset.mp hl
  have r := Fintype.mem_piFinset.mp hr
  exact add_le_add (sum_le_sum fun i _ =>
    Nat.add_le_add_right (mem_range_succ_iff.mp (l i)) 1)
    (sum_le_sum fun i _ => mem_range_succ_iff.mp (r i))

private theorem pair_delta (a b : Input H) :
    (if a = b then 1 else 0 : ℤ) =
      (if a.1 = b.1 then 1 else 0) * (if a.2 = b.2 then 1 else 0) := by
  simp only [ite_zero_mul_ite_zero, one_mul, Prod.ext_iff]

theorem form_cancel (a b : Input H) :
    ∑ s ∈ options (data a), transform signed (data a) s * form s (data b) =
      if a = b then 1 else 0 := by
  rw [pair_delta, ← differences, ← differences]
  simp only [options, sum_product, sum_mul_sum, transform, form, data]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..

/-- The signed off-diagonal block has determinant det A times det B.
The second factor has determinant one by its lower right Schur complement. -/
private theorem det_offDiagonal (A B : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.fromBlocks 0 A (-B) 0).det = A.det * B.det := by
  have factor : Matrix.fromBlocks 0 A (-B) 0 =
      Matrix.fromBlocks A 0 (-B) B * Matrix.fromBlocks 0 1 (-1) 1 := by
    simp [Matrix.fromBlocks_multiply]
  rw [factor, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_one₂₂]
  simp

/-- At u=1 the apex rows pair only with the opposite apex. Grouping the
apex slots together gives a block triangular matrix with two signed pairings. -/
theorem collision (H E : ℕ) (a b : Pair (arity H)) (x y : Input E) :
    (M (1 : ℤ) a b.swap (data x) (data y.swap)).det =
      form a b * (if x = y then 1 else 0) := by
  let e := Equiv.sumSumSumComm (Fin (arity H)) (Fin (arity H)) (Fin (arity E)) (Fin (arity E))
  let L := M (1 : ℤ) a b.swap (data x) (data y.swap)
  let N := L.submatrix e e
  have t : N = Matrix.fromBlocks
      (Matrix.fromBlocks 0 (Matrix.of fun i j => C (a.1 i) (b.1 j))
        (-(Matrix.of fun i j => C (a.2 i) (b.2 j)).transpose) 0)
      0 N.toBlocks₂₁
      (Matrix.fromBlocks 0 (minor δ x.1 y.1) (-(minor δ x.2 y.2).transpose) 0) := by
    ext i j
    rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j)
    all_goals try rfl
    all_goals simp [N, L, e, M, data, mode, site, entry, minor, δ, eq_comm, pow_succ]
    all_goals rfl
  rw [← det_submatrix_equiv_self e]
  change N.det = _
  rw [t, det_fromBlocks_zero₁₂, det_offDiagonal, det_offDiagonal, det_transpose,
    det_transpose, delta_det, delta_det, pair_delta x y, form, kernel, kernel]

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
