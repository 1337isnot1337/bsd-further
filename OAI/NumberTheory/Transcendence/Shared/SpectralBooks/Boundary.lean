module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.FourPoint
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.ForwardDiff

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
def signed (i m : ℕ) : ℤ := (-1) ^ (i - m) * (i.choose m : ℤ) * (-1) ^ m

private theorem shifted (i j : ℕ) :
    ∑ m ∈ range (i + 1), signed i m * C m j = P j i := by
  have e : (fwdDiff 1)^[i] (fun n : ℕ => (n.choose j : ℤ)) j = P j i := by
    rcases le_or_gt i j with hij | hij
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      rw [fwdDiff_iter_choose, P, Nat.choose_symm_add]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [show j + k + 1 = k + 1 + j by omega, Function.iterate_add_apply,
      show (fwdDiff 1)^[j] (fun n : ℕ => (n.choose j : ℤ)) = fun x => (x.choose 0 : ℤ) by
        simpa only [add_zero] using fwdDiff_iter_choose (R := ℤ) 0 j]
    simp_rw [Nat.choose_zero_right, Nat.cast_one, Function.iterate_succ_apply, fwdDiff_const,
      fwdDiff_iter_eq_sum_shift, smul_zero, sum_const_zero, P, Nat.choose_eq_zero_of_lt
        (show j < k + 1 + j by omega), Nat.cast_zero]
  rw [← e, fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro m _
  rw [signed, C, ← mul_assoc, mul_assoc _ ((-1 : ℤ) ^ m) ((-1 : ℤ) ^ m),
    ← mul_pow, neg_mul_neg, one_mul,
    one_pow, mul_one, Nat.choose_symm_add, Nat.add_comm m j]
  simp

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

theorem form_cancel (a b : Input H) :
    ∑ s ∈ options (data a), transform signed (data a) s * form s (data b) =
      if a = b then 1 else 0 := by
  have e : (if a = b then 1 else 0 : ℤ) =
      (if a.1 = b.1 then 1 else 0) * (if a.2 = b.2 then 1 else 0) := by
    split_ifs <;> simp_all [Prod.ext_iff]
  rw [e, ← differences, ← differences]
  simp only [options, sum_product, sum_mul_sum, transform, form, data]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..

/-- At u=1 the apex rows pair only with the opposite apex. Reorder columns
and collect apex slots to see the block triangular determinant. -/
theorem collision (H E : ℕ) :
    ∃ z : ℤ, ∀ (a b : Pair (arity H)) (x y : Input E),
    z * (M (1 : ℤ) a b.swap (data x) (data y.swap)).det =
      form a b * (if x = y then 1 else 0) := by
  let σ := Equiv.sumComm (Half (arity H) (arity E)) (Half (arity H) (arity E))
  let e := Equiv.sumSumSumComm (Fin (arity H)) (Fin (arity H)) (Fin (arity E)) (Fin (arity E))
  refine ⟨(-1) ^ (arity H + arity E) * ↑(Equiv.Perm.sign σ), ?_⟩
  intro a b x y
  let L := M (1 : ℤ) a b.swap (data x) (data y.swap)
  let N := (L.submatrix id σ).submatrix e e
  have t : N = Matrix.fromBlocks
      (Matrix.fromBlocks (Matrix.of fun i j => C (a.1 i) (b.1 j)) 0 0
        (-(Matrix.of fun i j => C (a.2 i) (b.2 j)).transpose))
      0 N.toBlocks₂₁
      (Matrix.fromBlocks (minor δ x.1 y.1) 0 0 (-(minor δ x.2 y.2).transpose)) := by
    ext i j
    rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j)
    all_goals try rfl
    all_goals simp [N, L, e, σ, M, data, mode, site, entry, minor, δ, eq_comm, pow_succ]
    all_goals rfl
  change _ * L.det = _
  have hσ := det_permute' σ L
  simp only [Int.cast_id] at hσ
  rw [mul_assoc, ← hσ, ← det_submatrix_equiv_self e]
  change _ * N.det = _
  rw [t, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_neg, det_neg,
    det_transpose, det_transpose, delta_det, delta_det, form, kernel, kernel,
    Fintype.card_fin, Fintype.card_fin, pow_add]
  have h (n : ℕ) : (-1 : ℤ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  by_cases hx : x = y
  · subst y
    simp only [ite_true, mul_one]
    linear_combination (Matrix.of fun i j => C (a.1 i) (b.1 j)).det *
      (Matrix.of fun i j => C (a.2 i) (b.2 j)).det *
      ((-1 : ℤ) ^ arity E * (-1) ^ arity E * h (arity H) + h (arity E))
  · simp [hx]
    intro hy hz
    exact (hx (Prod.ext hz hy)).elim

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
