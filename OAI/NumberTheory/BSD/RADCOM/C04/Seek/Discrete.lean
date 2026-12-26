/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Right-endpoint simplex moments -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

open scoped BigOperators

variable {k : ℕ}

/-- Consecutive differences of the (r + 1)st powers telescope. The only term missing
from the right endpoint sum is the value at zero, which contributes at most 1 / k. -/
private lemma right_sum_lower (hk : 0 < k) (r : ℕ) {a : ℝ} (ha : a ≤ 1) :
    max a 0 ^ (r + 1) / (r + 1) ≤
      (𝔼 j : Fin k, max (a - (j.val + 1 : ℝ) / k) 0 ^ r) + 1 / k := by
  let f (i : ℕ) := max (a - i / (k : ℝ)) 0
  have step (i : ℕ) :
      f i ^ (r + 1) - f (i + 1) ^ (r + 1) ≤ 1 / k * (r + 1 : ℝ) * f i ^ r := by
    have nonneg (j : ℕ) : 0 ≤ f j := le_max_right ..
    have mono : f (i + 1) ≤ f i := by
      unfold f
      gcongr
      exact Nat.le_succ i
    refine (le_abs_self _).trans ((abs_pow_sub_pow_le ..).trans ?_)
    rw [Nat.add_sub_cancel, Nat.cast_succ, abs_of_nonneg (nonneg i),
      abs_of_nonneg (nonneg (i + 1)), max_eq_left mono]
    gcongr
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [sub_sub_sub_cancel_left, Nat.cast_succ, add_div, add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
  have last : f (k + 1) = 0 := by
    apply max_eq_right
    exact sub_nonpos.mpr (ha.trans ((one_le_div (by positivity)).mpr (by simp)))
  have h := Finset.sum_le_sum (s := Finset.range (k + 1)) fun i _ => step i
  rw [Finset.sum_range_sub' (fun i => f i ^ (r + 1)), last, zero_pow (Nat.succ_ne_zero r), sub_zero,
    ← Finset.mul_sum, Finset.sum_range_succ'] at h
  simp only [f, Nat.cast_succ, Nat.cast_zero, zero_div, sub_zero] at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← add_div,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => max (a - (i + 1 : ℝ) / k) 0 ^ r),
    div_le_iff₀ (by positivity)]
  refine h.trans ?_
  rw [mul_right_comm, one_div, ← div_eq_inv_mul]
  gcongr
  exact pow_le_one₀ (le_max_right ..) (max_le ha zero_le_one)

/-- Averaging a tuple amounts to averaging the first entry and the tail independently. -/
private lemma expect_cons (n : ℕ) (f : (Fin (n + 1) → Fin k) → ℝ) :
    (𝔼 j, f j) = 𝔼 j : Fin n → Fin k, 𝔼 a : Fin k, f (Fin.cons a j) := by
  have h := Fintype.expect_equiv (Fin.consEquiv (n := n) (fun _ => Fin k))
    (fun p => f (Fin.cons p.1 p.2)) f (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm] at h
  exact h.symm

/-- Averaging out a coordinate raises the exponent by one. Each step adds at most
1 / k to the error, independently of the exponent. -/
private lemma grid_lower (hk : 0 < k) (n r : ℕ) :
    (r.factorial : ℝ) / (n + r).factorial ≤
      (𝔼 j : Fin n → Fin k, max (1 - ∑ i, ((j i).val + 1 : ℝ) / k) 0 ^ r) + n / k := by
  let : NeZero k := ⟨hk.ne'⟩
  induction n generalizing r with
  | zero => simp [Nat.factorial_ne_zero]
  | succ n ih =>
    -- Divide the bound for the tail by r + 1 to cancel the extra factorial factor.
    have h := div_le_div_of_nonneg_right (ih (r + 1)) (by positivity : 0 ≤ (r : ℝ) + 1)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_div_assoc,
      mul_div_cancel_left₀ _ (by positivity), add_div, Finset.expect_div] at h
    rw [Nat.succ_add, Nat.cast_succ, add_div,
      add_comm (_ / (k : ℝ)) (1 / k), ← add_assoc _ (1 / (k : ℝ)), expect_cons]
    refine h.trans ?_
    refine add_le_add ?_ (div_le_self (by positivity) (by simp))
    -- Now apply the one-dimensional estimate for each fixed tail.
    rw [← Fintype.expect_const (ι := Fin n → Fin k) (1 / (k : ℝ)),
      ← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun j _ => ?_
    simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      add_comm (((_ : Fin k).val + 1 : ℝ) / k), ← sub_sub]
    exact right_sum_lower hk r (sub_le_self _ (Finset.sum_nonneg fun _ _ => by positivity))

public theorem discrete_lower
    (ι : Type*) [Fintype ι] [DecidableEq ι] (r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    : (r.factorial : ℝ) / (Fintype.card ι + r).factorial - r * Fintype.card ι / k
      ≤ 𝔼 j : ι → Fin k, max (1 - ∑ i, ((j i).val + 1 : ℝ) / k) 0 ^ r := by
  rw [sub_le_iff_le_add]
  refine (grid_lower hk (Fintype.card ι) r).trans (add_le_add ?_ ?_)
  · let e := (Fintype.equivFin ι).symm
    refine (Fintype.expect_equiv (e.arrowCongr (Equiv.refl (Fin k))) _ _ fun j => ?_).le
    congr 3
    exact (e.symm.sum_comp (fun i => ((j i).val + 1 : ℝ) / k)).symm
  · gcongr
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr)

end OAI.NumberTheory.BSD.RADCOM.Find
