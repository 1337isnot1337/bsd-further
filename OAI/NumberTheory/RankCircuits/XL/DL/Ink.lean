/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.DL.Spectrum
import Mathlib.RingTheory.Polynomial.Dickson

/-!
# Integral interpolation

All character differences within each determinant fiber are integral
polynomial functions of the spectral point. We work with a fixed
algebraically closed characteristic-zero field K (ultimately ℚp-bar).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset

namespace Strings

open Polynomial
variable {q : Primes} (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S : Strings q)

def InkRel (g h : G q) : Prop := ∃ p : ℤ[X], ∀ N : Noble K q, aeval (N.point S) p = N.χ g - N.χ h

omit [CharZero K] [IsAlgClosed K] in
theorem ink_const {g h} (c : ℤ) (e : ∀ N : Noble K q, N.χ g - N.χ h = c) : S.InkRel K g h :=
  ⟨C c, fun N => by simp [e]⟩

omit [CharZero K] [IsAlgClosed K] in
theorem ink_eq {g h} (e : ∀ N : Noble K q, N.χ g = N.χ h) : S.InkRel K g h :=
  S.ink_const K 0 (fun N => by rw [e]; simp)

omit [CharZero K] [IsAlgClosed K] in
theorem ink_scale (g s) : S.InkRel K (g * scalar s) g := S.ink_eq K (fun N => N.central.scalar' ..)

section
omit [CharZero K] [IsAlgClosed K]
variable {K S}

theorem InkRel.symm {g h} : S.InkRel K g h → S.InkRel K h g
  | ⟨p, e⟩ => ⟨-p, fun N => by simp [e]⟩

theorem InkRel.trans {g h i} : S.InkRel K g h → S.InkRel K h i → S.InkRel K g i
  | ⟨p, e⟩, ⟨r, f⟩ => ⟨p + r, fun N => by simp [e, f]⟩

end

theorem ink_u : S.InkRel K (u q) 1 :=
  S.ink_const K (-q.val) (fun N => by rw [N.χ_u S, N.rank_one S]; push_cast; ring)

theorem ink_tempered {r} [NeZero r] (g : G q) (i : Fin r)
    : S.InkRel K (tempered g i) (g ^ i.val) := by
  unfold tempered
  split
  · next e => subst i; simpa using S.ink_u K
  · exact S.ink_eq K (fun _ => rfl)

/-- The Dickson polynomial at the spectral point gives the sum of the two powers. -/
private theorem moment_eval (N : Noble K q) (i : ℕ) :
    aeval (N.point S) (dickson 1 (1 : ℤ) i) = N.moment S i := by
  have pos : 0 < #(N.labels S) := by
    rw [N.labels_count]
    decide
  obtain ⟨x, hx⟩ := Finset.card_pos.mp pos
  rw [N.point_at S hx, N.moment_at S hx, aeval_def, eval₂_eq_eval_map, map_dickson, map_one]
  exact dickson_one_one_eval_add_inv _ _ (mul_inv_cancel₀ (N.color_ne S hx)) i

theorem ink_pair (i : ℕ) : S.InkRel K (S.D ^ i) (S.B ^ i) := by
  let correction (r : ℕ) : ℤ[X] := if r ∣ i then (r : ℤ[X]) else 0
  refine ⟨dickson 1 1 i + correction (n q) - correction (m q), fun N => ?_⟩
  rw [N.difference, map_sub, map_add, S.moment_eval K N]
  unfold correction
  rw [apply_ite (aeval _), apply_ite (aeval _)]
  simp

omit [CharZero K] [IsAlgClosed K] in
theorem det_B : ∃ s, det S.B = S.a * s ^ 2 := by
  obtain ⟨i, h⟩ := S.a_bij.2 (det S.B)
  dsimp only at h
  rcases Nat.even_or_odd i.val with even | ⟨j, e⟩
  · -- If the determinant is a square, so is every power of this generator.
    have hd : IsSquare (det S.B) := h ▸ even.isSquare_pow S.a
    obtain ⟨r, hr⟩ := (generator_bij S.orderOf_det_B).2 S.a
    have ha : IsSquare S.a := hr ▸ hd.pow r.val
    obtain ⟨s, hs⟩ := (hd.div ha).exists_sq
    exact ⟨s, by rw [← hs, mul_div_cancel]⟩
  · refine ⟨S.a ^ j, ?_⟩
    rw [← h, e, pow_succ', mul_comm 2 j, pow_mul]

theorem ink_diag (a s : (k q)ˣ) : S.InkRel K (diagA a) (diagA (a * s ^ 2)) := by
  obtain ⟨i, rfl⟩ := S.a_bij.2 a
  obtain ⟨j, rfl⟩ := S.a_bij.2 s
  dsimp only
  -- One nonsplit period adds two to the split exponent and only scales B.
  have shift : S.a ^ i.val * (S.a ^ j.val) ^ 2 = S.a ^ (i.val + m q * j.val) := by
    rw [pow_add, pow_mul, ← n_add_two, pow_add, unit_pow, one_mul, pow_right_comm S.a 2]
  rw [shift, map_pow, map_pow]
  refine (S.ink_pair K i.val).trans (InkRel.trans ?_ (S.ink_pair K _).symm)
  rw [pow_add, pow_mul, S.B_pow, ← map_pow]
  exact (S.ink_scale K ..).symm

theorem ink_label (x : Tag q) : S.InkRel K (companion (S.label x)) (diagA (S.label x).2) := by
  rcases x with ⟨i | i, s⟩
  · refine (S.ink_eq K fun N => N.central.conj (S.tag_D i s)).trans ?_
    refine (S.ink_scale K ..).trans ((S.ink_tempered K ..).trans ?_)
    rw [S.det_split, D, ← map_pow]
    exact S.ink_diag K _ _
  · refine (S.ink_eq K fun N => N.central.conj (S.tag_B i s)).trans ?_
    refine (S.ink_scale K ..).trans ((S.ink_tempered K ..).trans ?_)
    refine (S.ink_pair K _).symm.trans ?_
    obtain ⟨t, h⟩ := S.det_B
    change S.InkRel K _ (diagA (det (S.B ^ i.val * scalar s)))
    rw [map_mul, map_pow, det_scalar, h, mul_pow, pow_right_comm _ 2, mul_assoc, ← mul_pow, D,
      ← map_pow]
    exact S.ink_diag K _ _

/-- Character variation within a determinant fiber is integral polynomial. -/
theorem ink (g) : S.InkRel K g (diagA (det g)) := by
  by_cases h : Scalar g
  · obtain ⟨s, rfl⟩ := h
    simpa using
      (S.ink_scale K 1 s).trans (by simpa using S.ink_diag K 1 s : S.InkRel K 1 (diagA (s ^ 2)))
  · refine (S.ink_eq K fun N => (N.central.conj (companion_conj h)).symm).trans ?_
    change S.InkRel K (companion (key g)) (diagA (key g).2)
    obtain ⟨x, h⟩ := S.has_label (key g)
    rw [← h]
    exact S.ink_label K x

/-- Integer-polynomial ink for Whittaker values. -/
def dyes (g : G q) : ℤ[X] := bite (fun x => Classical.choose (S.ink K (x * g)))

theorem dyes_eval (N : Noble K q) (g)
    : aeval (N.point S) (S.dyes K g) = bite (fun x => N.χ (x * g)) := by
  rw [dyes, map_bite, bite, bite]
  refine sum_congr rfl fun t _ => ?_
  rw [Classical.choose_spec (S.ink K _), Classical.choose_spec (S.ink K _)]
  simp only [map_mul, u, det_upper, mul_one]
  abel

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
