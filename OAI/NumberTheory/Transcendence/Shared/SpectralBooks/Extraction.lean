/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Boundary
public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Reflection
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Two integral factorizations of a crossing

Project to the truncated polynomial ring to use the nilpotent factorization.
One apex has fixed energy. We can therefore assign every coefficient
sum to the factor containing the other apex, keeping precisely one
channel per state.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound

open Polynomial Finset Fermion
open scoped Classical

variable {t m K k d : ℕ}

abbrev Output (t : ℕ) := ↥(states t)

def contribution (m l p w : ℕ) := low m (X ^ w * (X ^ l * (1 - X ^ 4) ^ p))

def embed (m : ℕ) : Channel m ↪ ℕ where
  toFun := index
  inj' := by
    rintro (a|a) (b|b) <;> simp [index] <;> omega

/-- Interleave the two species, whose costs are 4i+1 and 4i+3.
The resulting subset has the ordinary odd weight. -/
theorem truncated (hm : m ≤ t + 1) :
    ∃ f g : Pair k → Pair d → Output t → ℤ, ∀ l a b x y,
    low m (Q l X a b x y) = ∑ r : Output t,
      contribution m l (power a + power b) (weight r.val) * (f a x r * g b y r) := by
  let I := Ideal.span ({X ^ m} : Set (Polynomial ℤ))
  let φ := Ideal.Quotient.mk I
  have nil : φ X ^ m = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  obtain ⟨f, g, h⟩ := factor (k := k) (d := d) nil
  let w (s : Finset (Channel m)) := ∑ n ∈ s, (2 * index n + 1)
  let S := (univ : Finset (Finset (Channel m))).filter (fun s => w s ≤ t)
  let e (s : ↥S) : ↥(states t) :=
    ⟨s.val.map (embed m), by
      rw [mem_states, Int.ofNat_le, weight, sum_map]
      exact (mem_filter.mp s.property).2⟩
  have he : Function.Injective e := fun a b h =>
    Subtype.ext (Finset.map_injective (embed m) (congrArg Subtype.val h))
  refine ⟨fun a x => Function.extend e (fun s => f a x s.val) 0,
    fun b y => Function.extend e (fun s => g b y s.val) 0, fun l a b x y => ?_⟩
  let p : Polynomial ℤ := X ^ l * (1 - X ^ 4) ^ (power a + power b)
  let F (s : Finset (Channel m)) := X ^ (w s) * p * Polynomial.C (f a x s * g b y s)
  have reduce : low m (Q l X a b x y) = low m (∑ s, F s) := by
    have eq : φ (Q l X a b x y) = φ (∑ s, F s) := by
      rw [map_Q, Q, h, map_sum, mul_sum, mul_sum]
      apply sum_congr rfl
      intro s _
      have cast (z : ℤ) : φ (Polynomial.C z) = z := by simp
      simp only [F, p, w, map_mul, map_pow, map_one, map_sub, cast, Int.cast_mul]
      ac_rfl
    apply sum_congr rfl
    intro i hi
    have co := X_pow_dvd_iff.mp
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)) i (mem_range.mp hi)
    rwa [coeff_sub, sub_eq_zero] at co
  have drop : low m (∑ s, F s) = ∑ s : ↥S, low m (F s.val) := by
    rw [sum_coe_sort S (fun s => low m (F s))]
    simp only [low, finsetSum_coeff]
    rw [sum_comm]
    symm
    apply sum_subset (subset_univ _)
    intro s _ hs
    have h : t < w s := by simpa [S] using hs
    apply sum_eq_zero
    intro i hi
    unfold F
    rw [mul_assoc, coeff_X_pow_mul', ite_eq_right (by simp at hi; omega)]
  rw [reduce, drop]
  apply Fintype.sum_of_injective e he
  · intro i hi
    simp [Function.extend_apply' _ _ _ hi]
  · intro s
    have h : weight (e s).val = w s.val := by
      change weight (s.val.map (embed m)) = _
      rw [weight, sum_map]
      rfl
    simp only [he.extend_apply, F, contribution, low, coeff_mul_C, sum_mul, h]
    rfl

/-- After splitting the padded reciprocal degree between the two channels, the
excess budget (if any) gives unused output states. -/
theorem crossing_factors (H E t w : ℕ) (le : 8 * (H + E) ≤ t + w) :
    ∃ F : Factors (Input H) (Input E) (Output t) (Output w), ∀ i j x y,
      F.entry i j x y = if i = j ∧ x = y then 1 else 0 := by
  let i := min t (8 * (H + E))
  let j := 8 * (H + E) - i
  have htw : i + j = 8 * (H + E) := by unfold j i; omega
  obtain ⟨z, hz⟩ := collision H E
  obtain ⟨l, r, h⟩ := truncated (k := arity H) (d := arity E)
    (show i + 1 ≤ t + 1 by unfold i; omega)
  obtain ⟨l', r', h'⟩ := truncated (k := arity H) (d := arity E)
    (show j ≤ w + 1 by unfold j i; omega)
  let F : Factors (Input H) (Input E) (Output t) (Output w) :=
    ⟨fun u x s => ∑ a ∈ options (data u), transform signed (data u) a * z *
       contribution (i + 1) (pad (H + E) a (data x)) (power a + (level H).2) (weight s.val) *
         l a (data x) s,
     fun v y => r (data v).swap (data y.swap),
     fun u y s => ∑ a ∈ options (data u), transform signed (data u) a * z *
       (-1) ^ (power a + (level H).2) *
       contribution j (4 * (H + E - ((level H).2 + power (data y.swap)))) ((level H).2 + power a)
         (weight s.val) * r' a (data y.swap) s,
     fun v x => l' (data v).swap (data x)⟩
  refine ⟨F, fun u v x y => ?_⟩
  have he : (if u = v ∧ x = y then 1 else 0 : ℤ) =
      (if u = v then 1 else 0) * (if x = y then 1 else 0) := by
    by_cases huv : u = v <;> simp [huv]
  rw [he, ← form_cancel, sum_mul]
  simp only [F, Factors.entry, sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Output w))), ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have ev : power (data v).swap = power (data v) := by simp [power, sum_add_distrib]; omega
  rw [mul_assoc _ (form a _), ← hz, split_Q htw _ _ _ _ (Nat.add_le_add (max_le (within ha)
    (ev.trans_le (power_le _))) (max_le (power_le _) (power_le _))), h, h', ev, power_data v]
  simp only [pad, ev, power_data v, mul_add, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ac_rfl

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
