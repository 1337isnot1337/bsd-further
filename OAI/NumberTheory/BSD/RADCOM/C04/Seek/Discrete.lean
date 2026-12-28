/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.Moments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect

/-! # Right-endpoint simplex moments -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find

open scoped BigOperators

variable {k : ℕ}

/-- For a decreasing function, the integral lies between the right and left sums.
If the last value is nonnegative, the first rectangle bounds their difference. -/
public lemma right_sum_bounds (k m : ℕ) {f : ℝ → ℝ} (hf : Antitone f)
    (last : 0 ≤ f (m / (k : ℝ))) :
    let S := (∑ i ∈ Finset.range m, f (((i : ℝ) + 1) / k)) / k
    (∫ x in (0 : ℝ)..m / (k : ℝ), f x) ∈ Set.Icc S (S + f 0 / k) := by
  have anti : AntitoneOn (fun x : ℝ => f (x / k)) (Set.Icc 0 (0 + (m : ℝ))) :=
    fun _ _ _ _ h => hf (div_le_div_of_nonneg_right h (by positivity))
  have left := anti.integral_le_sum
  have right := anti.sum_le_integral
  simp only [zero_add, Nat.cast_succ] at left right
  have extra := left.trans (le_add_of_nonneg_right last)
  rw [← Finset.sum_range_succ, Finset.sum_range_succ'] at extra
  simp only [Nat.cast_succ, Nat.cast_zero, zero_div] at extra
  have scale := intervalIntegral.inv_mul_integral_comp_div (a := 0) (b := m) (f := f) (k : ℝ)
  rw [zero_div, ← div_eq_inv_mul] at scale
  dsimp only
  rw [← scale, ← add_div]
  exact ⟨div_le_div_of_nonneg_right right (by positivity),
    div_le_div_of_nonneg_right extra (by positivity)⟩

/-- The right endpoint sum misses at most the rectangle of height one at zero. -/
private lemma right_sum_lower (hk : 0 < k) (r : ℕ) {a : ℝ} (ha : a ≤ 1) :
    max a 0 ^ (r + 1) / (r + 1) ≤
      (𝔼 j : Fin k, max (a - (j.val + 1 : ℝ) / k) 0 ^ r) + 1 / k := by
  have anti : Antitone (fun x : ℝ => max (a - x) 0 ^ r) := by
    intro x y h
    exact pow_le_pow_left₀ (le_max_right ..) (max_le_max (sub_le_sub_left h a) le_rfl) r
  have bound := (right_sum_bounds k k anti (pow_nonneg (le_max_right ..) _)).2
  rw [div_self (by positivity), sub_zero] at bound
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => max (a - (i + 1 : ℝ) / k) 0 ^ r)]
  refine le_trans ?_ (bound.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (pow_le_one₀ (le_max_right ..) (max_le ha zero_le_one))
      (by positivity))))
  rcases r.eq_zero_or_pos with rfl | hr
  · simpa using max_le ha zero_le_one
  have exactMoment := Cube.pos_pow_affine hr zero_lt_one ha
  rw [Cube.law, ← intervalIntegral.integral_of_le zero_le_one, mul_one] at exactMoment
  simpa only [one_mul] using exactMoment.ge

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
