module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.FourPoint
import Mathlib.Tactic.LinearCombination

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

theorem power_le (a : Input H) : power (data a) ≤ H := by
  have h (i : Label H) : 2 * ∑ j, listOf i j + arity H ≤ H := by
    have e := label_weight_le i
    rw [weight_enumeration _ (label_arity i), sum_add_distrib, ← mul_sum] at e
    simpa [listOf] using e
  have hl := h a.1
  have hr := h a.2
  simp [power, data, sum_add_distrib]
  omega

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

private theorem apex_det (i j : Label H) :
    (minor C i j).det = pairing i.val j.val := by
  have e : minor C i j = Matrix.of fun r s =>
      (-1 : ℤ)^(listOf i r) * (minor (fun m n => ((m+n).choose m : ℤ)) i j) r s := rfl
  rw [e, det_mul_column, pairing, stateMinor_of_card _ (label_arity i) (label_arity j),
    pairingSign, prod_pow_eq_pow_sum]
  have h : ∑ r, listOf i r = ∑ n ∈ i.val, n := by
    simpa [listOf] using (sum_map univ (i.val.orderEmbOfFin (label_arity i)).toEmbedding
      (fun n => n)).symm
  rw [h]
  rfl

def gram (H : ℕ) : Matrix (Input H) (Input H) ℤ :=
  Matrix.of fun i j => pairing i.1.val j.1.val * pairing i.2.val j.2.val

theorem gram_inverse (H : ℕ) : ∃ B, B * gram H = 1 := by
  obtain ⟨A, h⟩ := pairing_left_inverse H
  refine ⟨Matrix.of fun i j => A i.1 j.1 * A i.2 j.2, ?_⟩
  ext ⟨i, j⟩ ⟨r, s⟩
  simp only [gram, mul_apply, Fintype.sum_prod_type, of_apply, one_apply, Prod.mk.injEq]
  conv_lhs =>
    arg 2; ext m; arg 2; ext n; rw [mul_mul_mul_comm]
  simp_rw [← mul_sum, ← sum_mul]
  have t := congrArg (fun M => M i r) h
  have u := congrArg (fun M => M j s) h
  simp only [mul_apply, of_apply, one_apply] at t u
  rw [t, u]
  split_ifs <;> simp_all

/-- At u=1 the apex rows pair only with the opposite apex. Reorder columns
and collect apex slots to see the block triangular determinant. -/
theorem collision (H E : ℕ) :
    ∃ z : ℤ, ∀ (a b : Input H) (x y : Input E),
    z * (M (1 : ℤ) (data a) (data b.swap) (data x) (data y.swap)).det =
      gram H a b * (if x = y then 1 else 0) := by
  let σ := Equiv.sumComm (Half (arity H) (arity E)) (Half (arity H) (arity E))
  let e := Equiv.sumSumSumComm (Fin (arity H)) (Fin (arity H)) (Fin (arity E)) (Fin (arity E))
  refine ⟨(-1)^(arity H + arity E) * ↑(Equiv.Perm.sign σ), ?_⟩
  intro a b x y
  let L := M (1 : ℤ) (data a) (data b.swap) (data x) (data y.swap)
  let N := (L.submatrix id σ).submatrix e e
  have t : N = Matrix.fromBlocks
      (Matrix.fromBlocks (minor C a.1 b.1) 0 0 (-(minor C a.2 b.2).transpose))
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
    det_transpose, det_transpose, apex_det, apex_det, delta_det, delta_det, gram, of_apply,
    Fintype.card_fin, Fintype.card_fin, pow_add]
  have h (n : ℕ) : (-1 : ℤ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  by_cases hx : x = y
  · subst y
    simp only [ite_true, mul_one]
    linear_combination pairing a.1.val b.1.val * pairing a.2.val b.2.val *
      ((-1 : ℤ)^arity E * (-1)^arity E * h (arity H) + h (arity E))
  · simp [hx]
    intro hy hz
    exact (hx (Prod.ext hz hy)).elim

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
