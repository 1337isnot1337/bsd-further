/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.RingTheory.Ideal.Span

namespace OAI.NumberTheory.RankCircuits

/-- Regularity of the modulus lets us reverse the roles of the two factors. -/
public theorem cancel_mod_swap {M : Type*} [CommMonoid M] {a b : M}
    (ha : IsLeftRegular a) (hc : ∀ x, a ∣ b * x → a ∣ x) :
    ∀ x, b ∣ a * x → b ∣ x := by
  rintro x ⟨y, e⟩
  obtain ⟨z, rfl⟩ := hc y ⟨x, e.symm⟩
  exact ⟨z, ha (e.trans (mul_left_comm b a z))⟩

variable {R : Type*} [CommRing R] {a b : R}

/-- Multiplication by b is injective modulo a exactly when the preimage
of (a, bz) under multiplication by b is (a, z) for every z. -/
public theorem cancel_pair_iff :
    (∀ x, a ∣ b * x → a ∣ x) ↔
      ∀ z x, b * x ∈ Ideal.span {a, b * z} ↔ x ∈ Ideal.span {a, z} := by
  constructor
  · intro hc z x
    rw [Ideal.mem_span_pair, Ideal.mem_span_pair]
    constructor
    · rintro ⟨r, s, e⟩
      have hd : a ∣ b * (x - s * z) := by
        refine ⟨r, ?_⟩
        rw [mul_sub, ← e, mul_left_comm b s, add_sub_cancel_right, mul_comm]
      obtain ⟨t, ht⟩ := hc _ hd
      exact ⟨t, s, by rw [mul_comm t, ← ht, sub_add_cancel]⟩
    · rintro ⟨r, s, rfl⟩
      exact ⟨b * r, s, by rw [mul_add, mul_assoc, mul_left_comm s b]⟩
  · intro h x
    simpa only [mul_zero, Ideal.span_pair_zero, Ideal.mem_span_singleton] using
      (h 0 x).mp

/-- Cancel a common power in a two-generator ideal without assuming
that either generator is regular in the ambient ring. -/
public theorem cancel_pair_pow (hc : ∀ x, a ∣ b * x → a ∣ x) (k m : ℕ) (x : R) :
    b ^ m * x ∈ Ideal.span {a, b ^ (k + m)} ↔ x ∈ Ideal.span {a, b ^ k} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, pow_succ' b m, mul_assoc, pow_succ' b (k + m),
      cancel_pair_iff.mp hc, ih]

/-- An error gaining one level of the filtration lets us read precision k
from the first k observations. The dynamics on X need no algebraic structure. -/
public theorem digits_iff {X : Type*} (D : X → X) (u : X → R)
    (hc : ∀ x, a ∣ b * x → a ∣ x)
    (gain : ∀ (n : ℕ) x, u x ∈ Ideal.span {a, b ^ (n + 1)} →
      u x - b * u (D x) ∈ Ideal.span {a, b ^ (n + 2)})
    (k : ℕ) (x : X) :
    u x ∈ Ideal.span {a, b ^ k} ↔ ∀ i < k, u (D^[i] x) ∈ Ideal.span {a, b} := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, Nat.not_lt_zero, false_implies, implies_true, iff_true]
    exact Ideal.mem_span_pair.mpr ⟨0, u x, by simp⟩
  | succ k ih =>
    cases k with
    | zero => simp [Nat.lt_one_iff]
    | succ n =>
      -- At level n + 1 the error vanishes modulo the next ideal.
      have step (hx : u x ∈ Ideal.span {a, b ^ (n + 1)}) :
          u x ∈ Ideal.span {a, b ^ (n + 2)} ↔
            u (D x) ∈ Ideal.span {a, b ^ (n + 1)} := by
        rw [← cancel_pair_iff.mp hc (b ^ (n + 1)) (u (D x)), ← pow_succ']
        have error := gain n x hx
        have h := (Ideal.span {a, b ^ (n + 2)}).add_mem_iff_right
          (b := b * u (D x)) error
        simpa only [sub_add_cancel] using h
      constructor
      · intro hx
        have prev : u x ∈ Ideal.span {a, b ^ (n + 1)} := by
          have inclusion : Ideal.span {a, b ^ (n + 2)} ≤ Ideal.span {a, b ^ (n + 1)} := by
            rw [Ideal.span_insert, Ideal.span_insert]
            exact sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr
              (pow_dvd_pow b (Nat.le_succ _))) _
          exact inclusion hx
        rintro (_ | i) hi
        · exact (ih x).mp prev 0 (Nat.zero_lt_succ _)
        · exact (ih (D x)).mp ((step prev).mp hx) i (Nat.lt_of_succ_lt_succ hi)
      · intro hd
        have prev := (ih x).mpr fun i hi => hd i (Nat.lt_succ_of_lt hi)
        exact (step prev).mpr ((ih (D x)).mpr fun i hi => hd (i + 1) (Nat.succ_lt_succ hi))

/-- With zero modulus, observe the difference of two trajectories. -/
public theorem dvd_sub_iff_digits (D : R → R) (hb : IsLeftRegular b)
    (gain : ∀ (n : ℕ) x y, b ^ (n + 1) ∣ x - y →
      b ^ (n + 2) ∣ (x - b * D x) - (y - b * D y))
    (k : ℕ) (x y : R) :
    b ^ k ∣ x - y ↔ ∀ i < k, b ∣ D^[i] x - D^[i] y := by
  have hc : ∀ z, (0 : R) ∣ b * z → (0 : R) ∣ z := by
    intro z hz
    rw [zero_dvd_iff] at hz ⊢
    exact hb (hz.trans (mul_zero b).symm)
  let step := Prod.map D D
  let diff : R × R → R := fun z => z.1 - z.2
  have iter (i : ℕ) : step^[i] (x, y) = (D^[i] x, D^[i] y) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [step, Prod.map_apply, Function.iterate_succ_apply']
  have h := digits_iff step diff hc (by
    rintro n ⟨v, w⟩ hvw
    simp only [Ideal.span_insert_zero, Ideal.mem_span_singleton] at hvw ⊢
    change b ^ (n + 2) ∣ (v - w) - b * (D v - D w)
    rw [mul_sub, sub_sub_sub_comm]
    exact gain n v w hvw) k (x, y)
  simpa only [Ideal.span_insert_zero, Ideal.mem_span_singleton, iter, diff] using h

end OAI.NumberTheory.RankCircuits
