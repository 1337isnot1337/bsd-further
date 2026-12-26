/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Gal.TW

import OAI.NumberTheory.RankCircuits.XL.Seed.Swoop
import OAI.NumberTheory.RankCircuits.XL.Seed.Patch

/-! # The auxiliary primes theorem

Taylor–Wiles sets with a sharp upper bound on framed relative cocycles.
-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open Gal North in
/-- Auxiliary primes with the requisite upper bound on relative tangents. -/
theorem exists_auxiliary_primes
    {p : Nat.Primes} (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5) (a : Anchor p) (had : a.bar.Adequate)
    (S : Finset Nat.Primes) (hm : p ∈ S) (hur : ∀ q ∉ S, a.bar.Ur q)
    : ∃ h : ℕ, ∀ n : ℕ,
      1 ≤ n
        → ∃ Q : Finset Nat.Primes,
          Q.card = h ∧ a.Aux S n Q
            ∧ ∀ t : Finset ((GQ → sl p) × (S → sl p)),
              (∀ z ∈ t, a.bar.Framed S Q z.1 z.2) → t.card ≤ (p : ℕ) ^ (h + 2) := by
  obtain ⟨_, _, _⟩ := swoop
  obtain ⟨K, f, n, ⟨d⟩⟩ := dispatch hp had hm hur
  obtain ⟨s⟩ := salvo K hm
  refine ⟨Nat.card (s.new.Registry 1), fun n _ ↦ ?_⟩
  obtain ⟨T, card, aux, h⟩ := d.pick s n
  rw [← card]
  exact ⟨T, rfl, aux, fun t framed ↦ (d.encode s aux.1 t framed).trans h⟩

end OAI.NumberTheory.RankCircuits.XL.Seed
