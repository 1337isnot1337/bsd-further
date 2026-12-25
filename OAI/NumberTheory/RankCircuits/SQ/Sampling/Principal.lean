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

open Finset in
/--
`r`-adic expansion: if every element is congruent modulo `r` to some element of `bits 1 d`,
then for every `n`, every element is congruent modulo `r ^ n` to a polynomial
`∑ i < n, c i * r ^ i` whose coefficients `c i` all lie in `bits 1 d`.
-/
private theorem expansion (r : A) (d : List A) (digit : ∀ x, ∃ y ∈ bits 1 d, r ∣ x - y)
    (n : ℕ) (x : A)
    : ∃ c : ℕ → A, (∀ i, c i ∈ bits 1 d) ∧ r ^ n ∣ x - ∑ i ∈ range n, c i * r ^ i := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => 0, fun _ => bits_zero _ _, by simp⟩
  | succ n ih =>
    -- Take the lowest digit `y` of `x`, then expand the quotient `t = (x - y) / r`.
    obtain ⟨y, p, t, e⟩ := digit x
    obtain ⟨c, mem, s, f⟩ := ih t
    refine ⟨fun i => Nat.casesOn i y c, fun i => by cases i <;> simp [p, mem], s, ?_⟩
    have shift : ∑ i ∈ range n, c i * r ^ (i + 1) = r * ∑ i ∈ range n, c i * r ^ i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_range_succ']
    simp only [shift]
    linear_combination e + r * f

theorem principal_full
    [Finite A] [IsPrincipalIdealRing A] (k : ℕ) (bound : Nat.card A ≤ 2 ^ (2 ^ k))
    : ∃ l : List A, l.length = 4 * k ∧ Full l := by
  let N := nilradical A
  let r := Submodule.IsPrincipal.generator N
  have span : Ideal.span {r} = N := Submodule.IsPrincipal.span_singleton_generator N
  have nil : r ∈ N := span ▸ Ideal.mem_span_singleton.mpr dvd_rfl
  let f := Ideal.Quotient.mk N
  have sur : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsReduced (A ⧸ nilradical A) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have := Finite.of_surjective f sur
  obtain ⟨l, len, h⟩ :=
    reduced_full (A ⧸ nilradical A) k ((Nat.card_le_card_of_surjective f sur).trans bound)
  -- Lift the `3 * k` colors of the reduced quotient: they give every residue modulo `r`.
  obtain ⟨d, e, a⟩ := lift_cover f sur h
  have digit (x : A) : ∃ y ∈ bits 1 d, r ∣ x - y := by
    obtain ⟨y, p, t⟩ := a (f x)
    refine ⟨y, p, ?_⟩
    rw [← Ideal.mem_span_singleton, span]
    exact Ideal.Quotient.eq.mp t.symm
  -- Since `r ^ (2 ^ k) = 0`, every element is a polynomial of degree `< 2 ^ k` in `r`,
  -- which `k` more colors realize.
  obtain ⟨l', len', pow⟩ := powers k r d
  refine ⟨l', by omega, fun x => ?_⟩
  obtain ⟨c, mem, t⟩ := expansion r d digit (2 ^ k) x
  rw [nildepth r nil _ bound, zero_dvd_iff, sub_eq_zero] at t
  exact t ▸ pow c mem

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
