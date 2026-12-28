/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Data.SetLike.Basic

/-!
# Cofinite set of primes
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM

/-- A cofinite set of rational primes (the "good primes"). -/
structure GoodSet where
  carrier : Set Nat.Primes
  cofinite : carrierᶜ.Finite

namespace GoodSet

instance : SetLike GoodSet Nat.Primes where
  coe := carrier
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

instance : PartialOrder GoodSet := .ofSetLike GoodSet Nat.Primes

lemma eventually_mem (s : GoodSet) : ∀ᶠ p in Filter.cofinite, p ∈ s := s.cofinite

lemma infinite (s : GoodSet) : (s : Set Nat.Primes).Infinite := by
  change s.carrier.Infinite
  simpa using s.cofinite.infinite_compl

instance (s : GoodSet) : Infinite s := s.infinite.to_subtype

lemma exists_mem (s : GoodSet) : ∃ p : Nat.Primes, p ∈ s := s.infinite.nonempty

lemma exists_mem_ne (s : GoodSet) (p : Nat.Primes) : ∃ q : Nat.Primes, q ∈ s ∧ q ≠ p :=
  (s.eventually_mem.and (Filter.eventually_cofinite_ne p)).exists

lemma exists_pair (s : GoodSet) :
    ∃ p ∈ s, ∃ q ∈ s, p ≠ q :=
  let ⟨p,hp⟩ := s.exists_mem
  let ⟨q,hq,h⟩ := s.exists_mem_ne p
  ⟨p,hp,q,hq,h.symm⟩

instance : OrderTop GoodSet where
  top := ⟨Set.univ, by simp⟩
  le_top _ := Set.subset_univ _

instance : Inhabited GoodSet := ⟨⊤⟩

end GoodSet
end OAI.NumberTheory.BSD.RADCOM
