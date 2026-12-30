/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Boundary
public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Reflection
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Two integral factorizations of a crossing

Project to the truncated polynomial ring to use the nilpotent factorization.
Both bases and one apex have fixed energy. Only the other apex varies
in the signed differences. Its factor can therefore carry the cutoff
for the reciprocal sum, keeping one channel per output state.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound

open Polynomial Finset Fermion
open scoped Classical

variable {k d : ℕ}

abbrev Output (t : ℕ) := ↥(states t)

def contribution (m p w : ℕ) := low m (X ^ w * (1 - X ^ 4) ^ p)

def embed (m : ℕ) : Channel m ↪ ℕ where
  toFun := index
  inj' := by
    rintro (a|a) (b|b) <;> simp [index] <;> omega

/-- Interleave the two species, whose costs are 4i+1 and 4i+3.
The resulting subset has the ordinary odd weight. The same factors
work for every prefix of the first t + 1 coefficients. -/
theorem truncated (t : ℕ) :
    ∃ f g : Pair k → Pair d → Output t → ℤ, ∀ m ≤ t + 1, ∀ a b x y,
    low m (M X a b x y).det = ∑ r : Output t,
      contribution m (power a + power b) (weight r.val) * (f a x r * g b y r) := by
  let I := Ideal.span ({X ^ (t + 1)} : Set (Polynomial ℤ))
  let φ := Ideal.Quotient.mk I
  have nil : φ X ^ (t + 1) = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  obtain ⟨f, g, h⟩ := factor (k := k) (d := d) nil
  let e := Finset.map (embed (t + 1))
  have he : Function.Injective e := Finset.map_injective (embed (t + 1))
  let extend (f : Finset (Channel (t + 1)) → ℤ) (r : State) := Function.extend e f 0 r
  refine ⟨fun a x r => extend (f a x) r.val, fun b y r => extend (g b y) r.val,
    fun m hm a b x y => ?_⟩
  let p : Polynomial ℤ := (1 - X ^ 4) ^ (power a + power b)
  let term (r : State) := X ^ weight r * p *
    Polynomial.C (extend (f a x) r * extend (g b y) r)
  have eq : φ (M X a b x y).det = φ (∑ r ∈ states t, term r) := by
    rw [map_det_M, h, map_sum, mul_sum]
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
      simp only [term, map_mul, map_pow, pow_eq_zero_of_le ht nil, zero_mul]
    · intro r _ hr
      have outside : r ∉ Set.range e := by simpa [Set.mem_range] using hr
      simp [term, extend, Function.extend_apply' _ _ _ outside]
    · exact fun _ _ _ => rfl
  -- Congruence modulo X^(t+1) gives equality on each prefix.
  trans low m (∑ r ∈ states t, term r)
  · apply sum_congr rfl
    intro i hi
    have co := X_pow_dvd_iff.mp
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)) i ((mem_range.mp hi).trans_le hm)
    rwa [coeff_sub, sub_eq_zero] at co
  rw [← sum_coe_sort (states t) term]
  simp only [low, term, finsetSum_coeff, coeff_mul_C, contribution, sum_mul, p]
  rw [sum_comm]

/-- Split the determinant at degree t. The reciprocal sum needs at most
w coefficients, even before taking the signed differences. -/
theorem crossing_factors (H E t w : ℕ) (le : 8 * (H + E) ≤ t + w) :
    ∃ F : Factors (Input H) (Input E) (Output t) (Output w), ∀ i j x y,
      F.entry i j x y = if i = j ∧ x = y then 1 else 0 := by
  obtain ⟨l, r, h⟩ := truncated (k := arity H) (d := arity E) t
  obtain ⟨l', r', h'⟩ := truncated (k := arity H) (d := arity E) w
  let remaining (a : Pair (arity H)) :=
    4 * (power a + (level H).2 + (level E).2 + (level E).2) - t
  let F : Factors (Input H) (Input E) (Output t) (Output w) :=
    ⟨fun u x s => ∑ a ∈ options (data u), transform signed (data u) a *
       contribution (t + 1) (power a + (level H).2) (weight s.val) *
         l a (data x) s,
     fun v y => r (data v).swap (data y.swap),
     fun u y s => ∑ a ∈ options (data u), transform signed (data u) a *
       (-1) ^ (power a + (level H).2) *
       contribution (remaining a) ((level H).2 + power a) (weight s.val) *
         r' a (data y.swap) s,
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
  have budget : remaining a ≤ w := by
    have hv := power_le v
    have hx := power_le x
    rw [power_data] at hv hx
    unfold remaining
    have ha' := within ha
    omega
  have ev : power (data v).swap = (level H).2 := power_data v.swap
  rw [mul_assoc _ (form a _), ← collision H E, split_det t, ev, power_data x,
    power_data y.swap, h _ le_rfl, h' _ (Nat.le_succ_of_le budget)]
  simp only [ev, mul_add, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ac_rfl

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
