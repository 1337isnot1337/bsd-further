/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Boundary
public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Reflection
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Two integral factorizations of a crossing

Project to the truncated polynomial ring to use the nilpotent factorization.
Summing low coefficients introduces only a linear number of extra channels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound

open Polynomial Finset Fermion
open scoped Classical

variable {t m K k d : ℕ}

abbrev Output (t : ℕ) := ↥(states t) × Fin (t+1)

private theorem convolution (hm : m ≤ t+1) (p q : Polynomial ℤ) :
    low m (p*q) = ∑ r : Fin (t+1), p.coeff r * low m (X^r.val*q) := by
  simp only [low, mul_sum, coeff_X_pow_mul']
  rw [sum_comm (s := (univ : Finset (Fin (t+1))))]
  apply sum_congr rfl
  intro i hi
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => p.coeff x * q.coeff y)]
  rw [Fin.sum_univ_eq_sum_range (fun r => p.coeff r * if r ≤ i then q.coeff (i-r) else 0)]
  have he := (mem_range.mp hi).trans_le hm
  rw [← sum_subset (range_mono (Nat.succ_le_iff.mpr he)) (f := fun r =>
    p.coeff r * if r ≤ i then q.coeff (i-r) else 0)]
  · exact sum_congr rfl fun r hr => by simp [Nat.le_of_lt_succ (mem_range.mp hr)]
  · intro j _ hj
    simp [show ¬ j ≤ i by simp at hj; omega]

def embed (m : ℕ) : Channel m ↪ ℕ where
  toFun := index
  inj' := by
    rintro (a|a) (b|b) <;> simp [index] <;> omega

/-- Interleave the two species, whose costs are 4i+1 and 4i+3.
The resulting subset has the ordinary odd weight. -/
private theorem low_separate (hm : m ≤ t + 1)
    {A : Type} (p q : A → Finset (Channel m) → Polynomial ℤ) :
    ∃ f g : A → Output t → ℤ, ∀ a b,
      low m (∑ s, p a s * (X ^ (∑ n ∈ s, (2 * index n + 1)) * q b s)) =
      ∑ r, f a r * g b r := by
  let w (s : Finset (Channel m)) := ∑ n ∈ s, (2 * index n + 1)
  let S := (univ : Finset (Finset (Channel m))).filter (fun s => w s ≤ t)
  let e (s : ↥S) : ↥(states t) :=
    ⟨s.val.map (embed m), by
      rw [mem_states, Int.ofNat_le, weight, sum_map]
      exact (mem_filter.mp s.property).2⟩
  have he : Function.Injective e := fun a b h =>
    Subtype.ext (Finset.map_injective (embed m) (congrArg Subtype.val h))
  let l a (s : ↥S) (i : Fin (t + 1)) := (p a s.val).coeff i
  let r b (s : ↥S) (i : Fin (t + 1)) := low m (X ^ i.val * (X ^ (w s.val) * q b s.val))
  refine ⟨fun a y => Function.extend e (l a) 0 y.1 y.2,
    fun b y => Function.extend e (r b) 0 y.1 y.2, fun a b => ?_⟩
  let F (s : Finset (Channel m)) := p a s * (X ^ (w s) * q b s)
  have reduce : low m (∑ s, F s) = ∑ s : ↥S, low m (F s.val) := by
    rw [sum_coe_sort S (fun s => low m (F s))]
    simp only [low, finsetSum_coeff]
    rw [sum_comm]
    symm
    apply sum_subset (subset_univ _)
    intro s _ hs
    have h : t < w s := by simpa [S] using hs
    apply sum_eq_zero
    intro i hi
    rw [show F s = X ^ (w s) * (p a s * q b s) by unfold F; ac_rfl,
      coeff_X_pow_mul', ite_eq_right (by simp at hi; omega)]
  rw [reduce, Fintype.sum_prod_type]
  apply Fintype.sum_of_injective e he
  · intro i hi
    simp [Function.extend_apply' _ _ _ hi]
  · intro s
    simp only [he.extend_apply]
    exact convolution hm _ _

theorem truncated (K : ℕ) (hm : m ≤ t + 1) :
    ∃ f g : Pair k → Pair d → Output t → ℤ, ∀ a b x y,
    low m (Q K X a b x y) = ∑ r, f a x r * g b y r := by
  let I := Ideal.span ({X ^ m} : Set (Polynomial ℤ))
  let φ := Ideal.Quotient.mk I
  have nil : φ X ^ m = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  obtain ⟨l, r, h⟩ := factor (k := k) (d := d) nil
  let pol (f : Pair k → Pair d → Finset (Channel m) → ℤ)
      (z : Pair k × Pair d) (s : Finset (Channel m)) : Polynomial ℤ :=
    X ^ (pad K z.1 z.2) * (1 - X ^ 4) ^ (power z.1) * (f z.1 z.2 s : Polynomial ℤ)
  obtain ⟨f, g, fg⟩ := low_separate hm (pol l) (pol r)
  refine ⟨fun a x => f (a, x), fun b y => g (b, y), fun a b x y => ?_⟩
  rw [← fg]
  suffices ∀ p q : Polynomial ℤ, φ p = φ q → low m p = low m q by
    apply this
    rw [map_Q, Q, h, map_sum, mul_sum, mul_sum]
    apply sum_congr rfl
    intro s _
    simp only [pol, map_mul, map_pow, map_one, map_sub, map_intCast, Int.cast_mul, pow_add]
    ac_rfl
  intro p q hp
  apply sum_congr rfl
  intro i hi
  have co := X_pow_dvd_iff.mp
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hp)) i (mem_range.mp hi)
  rwa [coeff_sub, sub_eq_zero] at co

/-- Two copies of each wire are used. The output costs add to 8*(H+E)
because energy is quadratic in log dimension. -/
theorem crossing_factors (H E t w : ℕ) (htw : t + w = 8 * (H + E)) :
    ∃ F : Factors (Input H) (Input E) (Output t) (Output w), ∀ i j x y,
      F.entry i j x y = if i = j ∧ x = y then 1 else 0 := by
  obtain ⟨z, hz⟩ := collision H E
  obtain ⟨l, r, h⟩ := truncated (k := arity H) (d := arity E) (H + E) (le_refl (t + 1))
  obtain ⟨l', r', h'⟩ := truncated (k := arity H) (d := arity E) (H + E) (Nat.le_succ w)
  let F : Factors (Pair (arity H)) (Input E) (Output t) (Output w) :=
    ⟨fun i x s => z * l i (data x) s,
     fun j y => r j.swap (data y.swap),
     fun i y s => z * (-1) ^ power i * r' i (data y.swap) s,
     fun j x s => (-1) ^ power j.swap * l' j.swap (data x) s⟩
  have hf (i j : Pair (arity H)) (hi : power i ≤ H) (hj : power j.swap ≤ H) (x y : Input E) :
      F.entry i j x y = form i j * (if x = y then 1 else 0) := by
    rw [← hz, split_Q htw _ _ _ _ (Nat.add_le_add (max_le hi hj)
      (max_le (power_le _) (power_le _))), h, h', mul_add, pow_add]
    simp only [F, Factors.entry]
    rw [mul_sum, ← mul_assoc, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ => by ac_rfl
  refine ⟨F.pull (fun i : Input H => options (data i)) (fun i => transform signed (data i))
    (fun j => transform beta (data j)), fun i j x y => ?_⟩
  rw [Factors.pull_entry]
  have he : (if i = j ∧ x = y then 1 else 0 : ℤ) =
      (if i = j then 1 else 0) * (if x = y then 1 else 0) := by
    by_cases hij : i = j <;> simp [hij]
  rw [he, ← form_cancel, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [sum_mul]
  apply sum_congr rfl
  intro b hb
  have eq : power b.swap = power b := by simp [power, sum_add_distrib]; omega
  rw [hf a b (within ha) (eq.trans_le (within hb))]
  simp only [mul_assoc]

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
