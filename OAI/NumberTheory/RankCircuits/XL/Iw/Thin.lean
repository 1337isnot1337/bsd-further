/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Tilt
public import OAI.NumberTheory.RankCircuits.XL.Iw.Pack
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable
  {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ} {W : Kq p →* End ℤ_[p] H} {J : ι → End ℤ_[p] H}

/-- Growth input, including depth and periodicity consequences. -/
structure Thin (D : ι → End ℤ_[p] H) (E : Submodule ℤ_[p] H) (t : ℕ) : Prop where
  grade : Grade D
  depth : ∀ x, ∃ d, Cool D d x
  holds : Holds D E
  tor : ∀ x ∈ E, p.val • x = 0
  finite : ∀ d, {x | x ∈ E ∧ Cool D d x}.Finite
  small : ∀ s : Finset H, (∀ x ∈ s, x ∈ E ∧ Cool D (2 * t) x) → s.card < p.val ^ (t * t)

open Filter in
lemma crosses (p : Primes) (C : ℕ) :
    ∃ m : ℕ, C * p.val * (m + 2) ^ C < p.val ^ m := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have pos := zero_lt_one.trans hp
  -- The factor p² compensates for evaluating the limit at m + 2.
  have limit := (tendsto_pow_const_div_const_pow_of_one_lt C hp).const_mul
    ((p.val : ℝ) ^ 2 * (C * (p.val : ℝ)))
  rw [mul_zero] at limit
  obtain ⟨m, hm⟩ := eventually_atTop.mp (limit.eventually (gt_mem_nhds one_pos))
  have bound := hm (m + 2) (Nat.le_add_right _ _)
  rw [← mul_div_assoc, div_lt_one (pow_pos pos _), pow_add,
    mul_comm _ ((p.val : ℝ) ^ 2), mul_assoc, mul_lt_mul_iff_right₀ (pow_pos pos 2)] at bound
  exact ⟨m, by exact_mod_cast bound⟩

lemma Spin.thin (s : Spin W) (hp : 3 ≤ p.val) (holds : Holds (kPieces W) E)
    (tor : ∀ x ∈ E, p.val • x = 0) (C : ℕ)
    (bound : ∀ (m : ℕ) (u : Finset H), (∀ x ∈ u, x ∈ E ∧ FixedBall W (m+2) x) →
      u.card ≤ p.val ^ (C * p.val ^ m * (m+1)^C)) :
    ∃ t, Thin (kPieces W) E t := by
  have bd (m d : ℕ) (hd : d ≤ p.val ^ m) (u : Finset H)
      (hu : ∀ x ∈ u, x ∈ E ∧ Cool (kPieces W) d x) :
      u.card ≤ p.val ^ (C * p.val ^ m * (m+1)^C) := by
    apply bound
    intro x hx
    obtain ⟨xe, xc⟩ := hu x hx
    exact ⟨xe, (s.period hp).mp (xc.period_of (tor x xe) hd)⟩
  obtain ⟨m, hm⟩ := crosses p C
  refine ⟨p.val ^ m, s.grade hp, s.cool hp, holds, tor, ?_, ?_⟩
  · intro d
    by_contra hi
    obtain ⟨u, sub, card⟩ :=
      Set.Infinite.exists_subset_card_eq hi (p.val ^ (C * p.val ^ d * (d+1)^C) + 1)
    have h := bd d d (p_large _ _).le u (fun _ hx => sub hx)
    rw [card] at h
    exact Nat.not_succ_le_self _ h
  · intro u hu
    have hd : 2*p.val ^ m ≤ p.val ^ (m+1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ p.property.two_le
    refine (bd (m+1) _ hd u hu).trans_lt (Nat.pow_lt_pow_right p.property.one_lt ?_)
    rw [show C * p.val ^ (m+1) * (m+1+1)^C =
        (C * p.val * (m+2)^C) * p.val ^ m by rw [pow_succ]; ring]
    exact Nat.mul_lt_mul_of_pos_right hm (pow_pos p.property.pos _)

end OAI.NumberTheory.RankCircuits.XL.Iw
