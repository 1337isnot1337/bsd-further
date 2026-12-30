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

open Submodule.IsPrincipal in
theorem principal_full
    [Finite A] [IsPrincipalIdealRing A] (k : ℕ) (bound : Nat.card A ≤ 2 ^ (2 ^ k))
    : ∃ l : List A, l.length = 4 * k ∧ Full l := by
  let N := nilradical A
  let r := generator N
  obtain ⟨d, len, cover⟩ := residue_cover A k bound
  -- Subtract a residue representative and divide the difference by r.
  have digit (x : A) : ∃ t, x - r * t ∈ bits 1 d := by
    obtain ⟨y, hy, eq⟩ := cover (Ideal.Quotient.mk N x)
    obtain ⟨t, ht⟩ := (mem_iff_generator_dvd N).mp (Ideal.Quotient.eq.mp eq.symm)
    exact ⟨t, by rwa [← ht, sub_sub_cancel]⟩
  choose q hq using digit
  obtain ⟨l, length, expand⟩ := digit_expansion k r d
  refine ⟨l, by omega, fun x => ?_⟩
  -- Nilpotence kills the remaining term after 2 ^ k digits.
  have digits (i : ℕ) : q^[i] x - r * q^[i + 1] x ∈ bits 1 d := by
    rw [Function.iterate_succ_apply']
    exact hq _
  simpa [nildepth r (generator_mem N) _ bound] using expand (fun i => q^[i] x) digits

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
