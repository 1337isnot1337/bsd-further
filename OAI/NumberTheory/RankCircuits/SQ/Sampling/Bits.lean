/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Multilinear in the supplied colors with natural coefficients ≤ n. -/
def bits (n : ℕ) : List A → Set A
  | [] => {x | ∃ j : ℕ, j ≤ n ∧ (j : A) = x}
  | a :: l => {x | ∃ y ∈ bits n l, ∃ z ∈ bits n l, y + a*z = x}

theorem bits_zero (n : ℕ) (l : List A) : 0 ∈ bits n l := by
  induction l with
  | nil => rw [bits]; exact ⟨0, Nat.zero_le _, by simp⟩
  | cons _ _ ih => rw [bits]; exact ⟨0, ih, 0, ih, by simp⟩

theorem bits_map_lift (f : A →+* B) (n : ℕ) (l : List A) {x} (h : x ∈ bits n (l.map f))
    : ∃ y ∈ bits n l, f y = x := by
  induction l generalizing x with
  | nil =>
    rw [List.map_nil, bits] at h
    obtain ⟨m, b, rfl⟩ := h
    rw [bits]
    exact ⟨m, ⟨m, b, rfl⟩, map_natCast _ _⟩
  | cons a l ih =>
    rw [List.map_cons, bits] at h
    obtain ⟨_, p, _, q, rfl⟩ := h
    obtain ⟨y, u, rfl⟩ := ih p
    obtain ⟨z, v, rfl⟩ := ih q
    rw [bits]
    exact ⟨_, ⟨y, u, z, v, rfl⟩, by simp⟩

open Finset

/--
Adding the `k` colors `g ^ (2 ^ (k - 1)), …, g ^ 2, g` to `d` realizes every polynomial
`∑ i < 2 ^ k, c i * g ^ i` whose coefficients `c i` all lie in `bits 1 d`.
-/
theorem powers (k : ℕ) (g : A) (d : List A)
    : ∃ l : List A,
      l.length = d.length + k
        ∧ ∀ c : ℕ → A, (∀ i, c i ∈ bits 1 d) → ∑ i ∈ range (2^k), c i * g^i ∈ bits 1 l := by
  induction k with
  | zero => exact ⟨d, rfl, fun c h => by simpa using h 0⟩
  | succ k ih =>
    obtain ⟨l, e, h⟩ := ih
    refine ⟨g ^ (2 ^ k) :: l, by simp [e, Nat.add_assoc], fun c f => ?_⟩
    rw [bits, pow_succ, Nat.mul_two, sum_range_add]
    refine ⟨_, h _ f, _, h (fun i => c (2 ^ k + i)) (fun i => f _), ?_⟩
    rw [mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [pow_add]; ring

/-- If every digit `v i - g * v (i + 1)` lies in `bits 1 d`, then `k` extra colors
realize the first `2 ^ k` digits in base `g`, leaving the term `v (2 ^ k) * g ^ (2 ^ k)`. -/
theorem digit_expansion (k : ℕ) (g : A) (d : List A) :
    ∃ l : List A, l.length = d.length + k ∧
      ∀ v : ℕ → A, (∀ i, v i - g * v (i + 1) ∈ bits 1 d) →
        v 0 - v (2 ^ k) * g ^ (2 ^ k) ∈ bits 1 l := by
  obtain ⟨l, len, expand⟩ := powers k g d
  refine ⟨l, len, fun v digits => ?_⟩
  -- Each weighted digit is the difference of two successive weighted remainders.
  have step (i : ℕ) :
      (v i - g * v (i + 1)) * g ^ i = v i * g ^ i - v (i + 1) * g ^ (i + 1) := by
    rw [pow_succ]
    ring
  simpa only [step, sum_range_sub' (fun i => v i * g ^ i), pow_zero, mul_one] using
    expand _ digits

/-- The binary expansion of `n < 2 ^ (2 ^ k)` uses at most `2 ^ k` digits. -/
private theorem nat_bits (k : ℕ)
    : ∃ l : List A, l.length = k ∧ ∀ n : ℕ, n < 2 ^ (2 ^ k) → (n : A) ∈ bits 1 l := by
  obtain ⟨l, len, expand⟩ := digit_expansion k (2 : A) []
  refine ⟨l, by simpa using len, fun n hn => ?_⟩
  have digit (i : ℕ) : (↑(n / 2 ^ i) : A) - 2 * ↑(n / 2 ^ (i + 1)) ∈ bits 1 [] := by
    rw [bits, pow_succ, ← Nat.div_div_eq_div_mul]
    refine ⟨n / 2 ^ i % 2, by omega, eq_sub_iff_add_eq.mpr ?_⟩
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → A) (Nat.mod_add_div (n / 2 ^ i) 2)
  simpa [Nat.div_eq_of_lt hn] using expand (fun i => ↑(n / 2 ^ i)) digit

def Full (l : List A) := ∀ x, x ∈ bits 1 l

theorem field_full (F : Type*) [Field F] [Finite F] (k : ℕ) (bound : Nat.card F ≤ 2 ^ (2 ^ k))
    : ∃ l : List F, l.length = 2 * k ∧ Full l := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at bound
  let p := ringChar F
  obtain ⟨_, pp, _⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨pp⟩
  let : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F).toAlgebra
  let b := Field.powerBasisOfFiniteOfSeparable (ZMod p) F
  have ps : p ≤ 2 ^ (2 ^ k) := by
    refine le_trans
      (by simpa [ZMod.card] using Fintype.card_le_of_injective _ (algebraMap (ZMod p) F).injective)
      bound
  have small : b.dim ≤ 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, b.finrank] at bound
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
      ((Nat.pow_le_pow_left pp.two_le _).trans bound)
  obtain ⟨d, e, h⟩ := nat_bits (A := F) k
  obtain ⟨l, len, pow⟩ := powers k b.gen d
  refine ⟨l, by omega, fun x => ?_⟩
  let c (i : ℕ) : ZMod p := if hi : i < b.dim then b.basis.repr x ⟨i, hi⟩ else 0
  have eq : ∑ i ∈ range (2^k), algebraMap _ F (c i) * b.gen ^ i = x := by
    rw [← sum_subset (range_mono small), ← Fin.sum_univ_eq_sum_range]
    · simpa [c, b.basis_eq_pow, Algebra.smul_def] using b.basis.sum_repr x
    · exact fun i _ hi => by simp [c, mem_range.not.mp hi]
  rw [← eq]
  apply pow
  intro i
  rw [← ZMod.natCast_zmod_val (c i), map_natCast]
  exact h _ (lt_of_lt_of_le (c i).val_lt ps)

end OAI.NumberTheory.RankCircuits.SQ.Sampling
