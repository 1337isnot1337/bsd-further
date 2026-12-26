/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Sail
public import OAI.NumberTheory.RankCircuits.XL.Iw.Roller
public import OAI.NumberTheory.RankCircuits.XL.Iw.Breeze
public import OAI.NumberTheory.RankCircuits.XL.Iw.Flare
public import OAI.NumberTheory.RankCircuits.XL.Iw.Slope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H] {W : Kq p →* End ℤ_[p] H}

theorem exists_roller {E : Submodule ℤ_[p] H} (hp : 3 ≤ p.val) (s : Spin W)
    (holds : Holds (kPieces W) E) (tor : ∀ x ∈ E, p.val • x = 0)
    (h : ∃ C : ℕ, ∀ (m : ℕ) (t : Finset H),
      (∀ x ∈ t, x ∈ E ∧ FixedBall W (m + 2) x) → t.card ≤ p.val ^ (C * p.val ^ m * (m + 1) ^ C)) :
    ∃ b C, Roller (kPieces W) E b C := by
  obtain ⟨C, bound⟩ := h
  obtain ⟨t, thin⟩ := s.thin hp holds tor C bound
  exact thin.roll

theorem amplify {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → End ℤ_[p] H}
    {M : Submodule ℤ_[p] H} {n d : ℕ} {δ : End ℤ_[p] H} {x : H}
    (hp : 3 ≤ p.val) (s : Spin W) (h : Diamonds W J) (holds : Holds (gust W J) M)
    (sa : Sail W J n M) (cf : ∀ i, Commute δ (gust W J i)) (xm : x ∈ M)
    (hx : Cool (gust W J) d x) (ne : δ x ≠ 0) (t : ℕ)
    (budget : d + (Fintype.card ι + 4) * t ≤ n) :
    ∃ s : Finset H,
      p.val ^ (t ^ (Fintype.card ι + 4)) ≤ s.card
        ∧ ∀ y ∈ s, ∃ z ∈ M, Cool (gust W J) (d + (Fintype.card ι + 4) * t) z ∧ δ z = y :=
  (sa.loft hp s h holds).fire.flare (h.grade s hp) holds cf xm hx ne t _ (by simp; omega) budget

end OAI.NumberTheory.RankCircuits.XL.Iw
