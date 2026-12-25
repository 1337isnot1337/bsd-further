/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Relations compatible with finite sums and products

The versions of `Finset.prod_induction` for a relation between two values: it passes from
the terms to the totals as soon as it holds for the empty totals and for combined pairs.
-/

public section

namespace OAI.NumberTheory

variable {ι M N : Type*} {s : Finset ι}

/-- A relation that turns products into sums holds between a finite product and a finite sum. -/
theorem prod_sum_rel [CommMonoid M] [AddCommMonoid N] {R : M → N → Prop} {f : ι → M} {g : ι → N}
    (one : R 1 0) (mul : ∀ {a b c d}, R a c → R b d → R (a * b) (c + d))
    (h : ∀ i ∈ s, R (f i) (g i)) : R (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul h.1 (ih h.2)

/-- An additive relation holds between two finite sums. -/
theorem sum_rel [AddCommMonoid M] [AddCommMonoid N] {R : M → N → Prop} {f : ι → M} {g : ι → N}
    (zero : R 0 0) (add : ∀ {a b c d}, R a c → R b d → R (a + b) (c + d))
    (h : ∀ i ∈ s, R (f i) (g i)) : R (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  prod_sum_rel (M := Multiplicative M) zero add h

end OAI.NumberTheory
