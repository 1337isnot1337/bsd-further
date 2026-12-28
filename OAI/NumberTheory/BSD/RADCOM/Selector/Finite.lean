/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Algebra.Pi
public import OAI.NumberTheory.BSD.RADCOM.Selector.Defs

/-!
# Finite selectors

* To test equality it suffices to multiply by each singleton projector.
* `P.mix f`: assemble elements `f a` with selector applied on **left**.
* `P.combine B h` extends an action commuting with these projectors to functions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Set

variable {R S α : Type*} [Ring R] [Ring S]

namespace Selector
variable (P : Selector R α)

theorem eq_of_left [Finite α] {x y : R} (h : ∀ a, P {a} * x = P {a} * y) : x = y := by
  let := Fintype.ofFinite α
  rw [← one_mul x, ← one_mul y, ← P.sum_event, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ h i

/-- Assemble along singleton idempotents acting on the left. Used only for finite α. -/
def mix (f : α → R) := ∑ᶠ a, P {a} * f a

theorem mix_eq [Fintype α] (f : α → R) : P.mix f = ∑ a, P {a} * f a := finsum_eq_sum_of_fintype _

variable [Finite α]

theorem left_mix (f : α → R) (a) : P {a} * P.mix f = P {a} * f a := by
  let := Fintype.ofFinite α
  rw [P.mix_eq, Finset.mul_sum, Finset.sum_eq_single a, ← mul_assoc, P.mul_self]
  · intro b _ h
    rw [← mul_assoc, P.mul_of_disjoint (disjoint_singleton.mpr (Ne.symm h)), zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ a)).elim

@[simp]
theorem mix_const (x : R) : P.mix (fun _ ↦ x) = x := P.eq_of_left fun _ ↦ P.left_mix _ _

theorem mix_add (f g : α → R) : P.mix (fun a ↦ f a + g a) = P.mix f + P.mix g :=
  P.eq_of_left fun _ ↦ by rw [mul_add, P.left_mix, mul_add, P.left_mix, P.left_mix]

theorem mix_mul (f g : α → R) (hf : ∀ a, Commute (P {a}) (f a))
    : P.mix (fun a ↦ f a * g a) = P.mix f * P.mix g :=
  P.eq_of_left fun a ↦ by
    rw [P.left_mix, (hf a).left_comm, ← mul_assoc (P {a}), P.left_mix, (hf a).eq, mul_assoc,
      P.left_mix]

variable
  {k : Type*} [CommRing k] [Algebra k R] [Algebra k S] (B : S →ₐ[k] R)

/-- Extend a commuting algebra homomorphism to functions. -/
def combine (h : ∀ a x, Commute (P {a}) (B x)) : (α → S) →ₐ[k] R where
  toFun f := P.mix fun a ↦ B (f a)
  map_zero' := by simp
  map_one' := by simp
  map_add' f g := by simp only [Pi.add_apply, map_add]; exact P.mix_add _ _
  map_mul' f g := by
    simp only [Pi.mul_apply, map_mul]
    exact P.mix_mul _ _ (fun a ↦ h a _)
  commutes' x := by simp

end Selector
end OAI.NumberTheory.BSD.RADCOM
