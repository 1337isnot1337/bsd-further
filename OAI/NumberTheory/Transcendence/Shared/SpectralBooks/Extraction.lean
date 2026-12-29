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
  let e := Finset.map (embed m)
  have he : Function.Injective e := Finset.map_injective (embed m)
  let extend (f : Finset (Channel m) → ℤ) (r : State) := Function.extend e f 0 r
  refine ⟨fun a x r => extend (f a x) r.val, fun b y r => extend (g b y) r.val,
    fun l a b x y => ?_⟩
  let p : Polynomial ℤ := X ^ l * (1 - X ^ 4) ^ (power a + power b)
  let term (r : State) := X ^ weight r * p *
    Polynomial.C (extend (f a x) r * extend (g b y) r)
  have eq : φ (Q l X a b x y) = φ (∑ r ∈ states t, term r) := by
    rw [map_Q, Q, h, map_sum, mul_sum, mul_sum]
    trans ∑ r ∈ univ.image e, φ (term r)
    · rw [sum_image he.injOn]
      apply sum_congr rfl
      intro s _
      have cast (z : ℤ) : φ (Polynomial.C z) = z := by simp
      have cost : weight (e s) = ∑ n ∈ s, (2 * index n + 1) := sum_map _ _ _
      simp only [term, extend, he.extend_apply, p, map_mul, map_pow, map_one, map_sub, cast,
        Int.cast_mul, cost]
      ac_rfl
    -- Above the cutoff the monomial vanishes. Outside the image the factors vanish.
    apply sum_congr_of_eq_on_inter
    · intro r _ hr
      have ht : t < weight r := by simpa using hr
      have le := hm.trans (Nat.succ_le_of_lt ht)
      simp only [term, map_mul, map_pow, pow_eq_zero_of_le le nil, zero_mul]
    · intro r _ hr
      have outside : r ∉ Set.range e := by simpa [Set.mem_range] using hr
      simp [term, extend, Function.extend_apply' _ _ _ outside]
    · exact fun _ _ _ => rfl
  -- Congruence modulo X^m gives equality of the first m coefficients.
  trans low m (∑ r ∈ states t, term r)
  · apply sum_congr rfl
    intro i hi
    have co := X_pow_dvd_iff.mp
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)) i (mem_range.mp hi)
    rwa [coeff_sub, sub_eq_zero] at co
  rw [← sum_coe_sort (states t) term]
  simp only [low, term, finsetSum_coeff, coeff_mul_C, contribution, sum_mul, p]
  rw [sum_comm]

/-- After splitting the padded reciprocal degree between the two channels, the
excess budget (if any) gives unused output states. -/
theorem crossing_factors (H E t w : ℕ) (le : 8 * (H + E) ≤ t + w) :
    ∃ F : Factors (Input H) (Input E) (Output t) (Output w), ∀ i j x y,
      F.entry i j x y = if i = j ∧ x = y then 1 else 0 := by
  let i := min t (8 * (H + E))
  let j := 8 * (H + E) - i
  have htw : i + j = 8 * (H + E) := by unfold j i; omega
  obtain ⟨l, r, h⟩ := truncated (k := arity H) (d := arity E)
    (show i + 1 ≤ t + 1 by unfold i; omega)
  obtain ⟨l', r', h'⟩ := truncated (k := arity H) (d := arity E)
    (show j ≤ w + 1 by unfold j i; omega)
  let F : Factors (Input H) (Input E) (Output t) (Output w) :=
    ⟨fun u x s => ∑ a ∈ options (data u), transform signed (data u) a *
       contribution (i + 1) (pad (H + E) a (data x)) (power a + (level H).2) (weight s.val) *
         l a (data x) s,
     fun v y => r (data v).swap (data y.swap),
     fun u y s => ∑ a ∈ options (data u), transform signed (data u) a *
       (-1) ^ (power a + (level H).2) *
       contribution j (4 * (H + E - ((level H).2 + power (data y.swap)))) ((level H).2 + power a)
         (weight s.val) * r' a (data y.swap) s,
     fun v x => l' (data v).swap (data x)⟩
  refine ⟨F, fun u v x y => ?_⟩
  have he : (if u = v ∧ x = y then 1 else 0 : ℤ) =
      (if u = v then 1 else 0) * (if x = y then 1 else 0) := by
    rw [ite_zero_mul_ite_zero, one_mul]
  rw [he, ← form_cancel, sum_mul]
  simp only [F, Factors.entry, sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset (Output w))), ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have ev : power (data v).swap = power (data v) := by simp [power, sum_add_distrib]; omega
  have budget := Nat.add_le_add (max_le (within ha) (ev.trans_le (power_le v)))
    (max_le (power_le x) (power_le y.swap))
  rw [mul_assoc _ (form a _), ← collision H E, split_Q htw _ _ _ _ budget, h, h', ev, power_data v]
  simp only [pad, ev, power_data v, mul_add, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ac_rfl

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
