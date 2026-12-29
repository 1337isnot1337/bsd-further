/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.GroupTheory.Coset.Card

public import OAI.NumberTheory.RankCircuits.SQ.Sampling.Reduced
public import OAI.NumberTheory.RankCircuits.SQ.Units

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.SQ.Sampling

/-- Induct on `m`: the ideal `(r ^ (m + 1))`, if nonzero, uses up a factor of at least two. -/
private theorem nildepth {A : Type*} [CommRing A]
    [Finite A] (r : A) (nil : r ∈ nilradical A) (m : ℕ) (bound : Nat.card A ≤ 2 ^ m)
    : r ^ m = 0 := by
  induction m generalizing A with
  | zero => exact (Finite.card_le_one_iff_subsingleton.mp bound).elim _ _
  | succ m ih =>
    by_contra ne
    let J := Ideal.span {r ^ (m + 1)}
    have : Finite (A ⧸ J) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    have : Nontrivial J := Submodule.nontrivial_iff_ne_bot.mpr (by simpa [J] using ne)
    have two : 2 ≤ Nat.card J := Finite.one_lt_card
    have card : Nat.card A = Nat.card (A ⧸ J) * Nat.card J :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup J.toAddSubgroup
    have zero := ih (Ideal.Quotient.mk J r) (IsNilpotent.map nil _)
      (by rw [pow_succ] at bound; nlinarith)
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at zero
    obtain ⟨b, e⟩ := zero
    have unit := (mem_nilradical.mp (Ideal.mul_mem_right b _ nil)).isUnit_one_sub
    have low : r ^ m = 0 := unit.mul_left_cancel (by linear_combination e)
    exact ne (by rw [pow_succ, low, zero_mul])

variable {A : Type*} [CommRing A]

/-- Starting with representatives modulo `r`, add `k` colors to cover all classes
modulo `r ^ (2 ^ k)`. Each new color doubles the exponent. -/
private theorem double_precision (r : A) (d : List A)
    (digit : ∀ x, ∃ y ∈ bits 1 d, r ∣ x - y) (k : ℕ) :
    ∃ l : List A, l.length = d.length + k ∧ ∀ x, ∃ y ∈ bits 1 l, r ^ (2 ^ k) ∣ x - y := by
  induction k with
  | zero => exact ⟨d, rfl, by simpa using digit⟩
  | succ k ih =>
    obtain ⟨l, len, cover⟩ := ih
    let a := r ^ (2 ^ k)
    refine ⟨a :: l, by simp [len, Nat.add_assoc], fun x => ?_⟩
    -- Write x - y = a * t and t - z = a * s. Then x - (y + a * z) = a² * s.
    obtain ⟨y, hy, t, ht⟩ := cover x
    obtain ⟨z, hz, s, hs⟩ := cover t
    rw [bits, pow_succ, pow_mul, pow_two]
    refine ⟨y + a * z, ⟨y, hy, z, hz, rfl⟩, s, ?_⟩
    linear_combination ht + a * hs

open Submodule.IsPrincipal in
theorem principal_full
    [Finite A] [IsPrincipalIdealRing A] (k : ℕ) (bound : Nat.card A ≤ 2 ^ (2 ^ k))
    : ∃ l : List A, l.length = 4 * k ∧ Full l := by
  let N := nilradical A
  let r := generator N
  obtain ⟨d, len, cover⟩ := residue_cover A k bound
  have digit (x : A) : ∃ y ∈ bits 1 d, r ∣ x - y := by
    obtain ⟨y, hy, eq⟩ := cover (Ideal.Quotient.mk N x)
    exact ⟨y, hy, (mem_iff_generator_dvd N).mp (Ideal.Quotient.eq.mp eq.symm)⟩
  -- After k doublings the modulus is zero, so the representatives are exact.
  obtain ⟨l, length, approx⟩ := double_precision r d digit k
  refine ⟨l, by omega, fun x => ?_⟩
  obtain ⟨y, hy, h⟩ := approx x
  rw [nildepth r (generator_mem N) _ bound, zero_dvd_iff, sub_eq_zero] at h
  exact h.symm ▸ hy

private theorem to_units [Finite A] (two : IsUnit (2 : A)) (l : List A)
    : ∃ d : List Aˣ, d.length = 2 * l.length ∧ bits 1 l ⊆ bits 1 (d.map Units.val) := by
  induction l with
  | nil => exact ⟨[], rfl, fun _ h => h⟩
  | cons a l ih =>
    obtain ⟨d, len, h⟩ := ih
    obtain ⟨u, v, e⟩ := two_units two a
    refine ⟨u :: v :: d, by simp [len]; omega, ?_⟩
    rw [bits, List.map_cons, List.map_cons, bits, bits]
    rintro _ ⟨y, p, z, q, rfl⟩
    exact ⟨_, ⟨_, h p, _, h q, rfl⟩, z, ⟨_, h q, _, bits_zero _ _, by simp⟩, by rw [← e]; ring⟩

theorem unit_full
    [Finite A] [IsPrincipalIdealRing A]
    (two : IsUnit (2 : A))
    (k : ℕ) (bound : Nat.card A ≤ 2 ^ (2 ^ k))
    : ∃ l : List Aˣ, l.length = 8 * k ∧ Full (l.map Units.val) := by
  obtain ⟨b, e, p⟩ := principal_full k bound
  obtain ⟨l, g, h⟩ := to_units two b
  exact ⟨_, by omega, fun x => h (p x)⟩

end OAI.NumberTheory.RankCircuits.SQ.Sampling
