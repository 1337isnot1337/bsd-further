/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Relations compatible with finite sums and products

The versions of `Finset.prod_induction` for a relation between two values: it passes from
the terms to the totals as soon as it holds for the empty totals and for combined pairs.
-/

public section

namespace OAI.NumberTheory

variable {ι M N P : Type*} {s : Finset ι}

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

/-- A multiplicative relation holds between two finite products. -/
theorem prod_rel [CommMonoid M] [CommMonoid N] {R : M → N → Prop} {f : ι → M} {g : ι → N}
    (one : R 1 1) (mul : ∀ {a b c d}, R a c → R b d → R (a * b) (c * d))
    (h : ∀ i ∈ s, R (f i) (g i)) : R (∏ i ∈ s, f i) (∏ i ∈ s, g i) :=
  prod_sum_rel (N := Additive N) one mul h

/-- The version of `prod_sum_rel` for a relation between a product and two sums. -/
theorem prod_sum_sum_rel [CommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    {R : M → N → P → Prop} {f : ι → M} {g : ι → N} {k : ι → P} (one : R 1 0 0)
    (mul : ∀ {a b c d x y}, R a c x → R b d y → R (a * b) (c + d) (x + y))
    (h : ∀ i ∈ s, R (f i) (g i) (k i)) : R (∏ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, k i) := by
  simpa only [Prod.fst_sum, Prod.snd_sum] using
    prod_sum_rel (R := fun a (p : N × P) => R a p.1 p.2) (g := fun i => (g i, k i)) one mul h

/-- An additive relation between three values holds between three finite sums. -/
theorem sum_sum_sum_rel [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    {R : M → N → P → Prop} {f : ι → M} {g : ι → N} {k : ι → P} (zero : R 0 0 0)
    (add : ∀ {a b c d x y}, R a c x → R b d y → R (a + b) (c + d) (x + y))
    (h : ∀ i ∈ s, R (f i) (g i) (k i)) : R (∑ i ∈ s, f i) (∑ i ∈ s, g i) (∑ i ∈ s, k i) :=
  prod_sum_sum_rel (M := Multiplicative M) zero add h

/-- A function that turns products into sums does so for finite products. -/
theorem map_prod_of_mul [CommMonoid M] [AddCommMonoid N] (F : M → N) (one : F 1 = 0)
    (mul : ∀ a b, F (a * b) = F a + F b) (s : Finset ι) (f : ι → M) :
    F (∏ i ∈ s, f i) = ∑ i ∈ s, F (f i) :=
  prod_sum_rel (R := fun a b => F a = b) one (fun h k => by rw [mul, h, k]) fun _ _ => rfl

/-- An additive function commutes with finite sums. -/
theorem map_sum_of_add [AddCommMonoid M] [AddCommMonoid N] (F : M → N) (zero : F 0 = 0)
    (add : ∀ a b, F (a + b) = F a + F b) (s : Finset ι) (f : ι → M) :
    F (∑ i ∈ s, f i) = ∑ i ∈ s, F (f i) :=
  map_prod_of_mul (M := Multiplicative M) F zero add s f

end OAI.NumberTheory
