/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Para
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.GroupTheory.FreeAbelianGroup
import OAI.NumberTheory.BSD.RADCOM.ConvexSequence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Quadraticity from constant second differences on generators

If a nonnegative real-valued function on an abelian group has constant
second differences along generators, it has constant second differences
in all directions. We use this on formal theta words. See
`OAI.NumberTheory.BSD.RADCOM.C11.Gram.para_second`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Gram

open Function

section Group

variable {G : Type*} [AddCommGroup G]

/-- Centered second difference. -/
def d2 (f : G → ℝ) (x a : G) : ℝ := f (a + x) + f (a - x) - 2 * f a

theorem d2_zero (f : G → ℝ) (a : G) : d2 f 0 a = 0 := by simp [d2, two_mul]

theorem d2_neg (f : G → ℝ) (x a : G) : d2 f (-x) a = d2 f x a := by
  simp only [d2, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [add_comm (f _)]

theorem d2_comm (f : G → ℝ) (x y a : G) : d2 (d2 f x) y a = d2 (d2 f y) x a := by
  unfold d2
  rw [show a + y + x = a + x + y by abel, show a + y - x = a - x + y by abel,
    show a - y + x = a + x - y by abel, show a - y - x = a - x - y by abel]
  linarith

variable {f : G → ℝ} {x y a : G}

theorem d2_of_periodic (h : Periodic f x) (a : G) : d2 f x a = 0 := by
  rw [d2, h, h.sub_eq, two_mul, sub_self]

/-- The second difference along the orbit is the centered difference one step ahead. -/
private theorem along_ray (f : G → ℝ) (a x : G) (n : ℕ) :
    d2 f x (a + (n + 1) • x) =
      f (a + n • x) + f (a + (n + 2) • x) - 2 * f (a + (n + 1) • x) := by
  simp only [d2, show n + 2 = n + 1 + 1 by rfl, succ_nsmul, ← add_assoc, add_sub_cancel_right]
  rw [add_comm (f _)]

theorem periodic_of_concave (hf : ∀ a, 0 ≤ f a) (h : ∀ a, d2 f x a ≤ 0) : Periodic f x := by
  -- Negating the values gives a convex sequence bounded above on each ray.
  have forward (a y : G) (hy : ∀ b, d2 f y b ≤ 0) : f a ≤ f (a + y) := by
    suffices -f (a + (1 : ℕ) • y) ≤ -f (a + (0 : ℕ) • y) by simpa using this
    refine nat_slope_nonpos (fun n => -f (a + n • y)) ?_ ⟨0, fun _ => neg_nonpos.mpr (hf _)⟩
    intro n
    have step := hy (a + (n + 1) • y)
    rw [along_ray] at step
    linarith only [step]
  intro a
  refine le_antisymm ?_ (forward a x h)
  simpa using forward (a + x) (-x) (fun b => (d2_neg f x b).trans_le (h b))

theorem d2_nonneg_of_periodic (hf : ∀ a, 0 ≤ f a) (h : Periodic (d2 f x) x) (a : G)
    : 0 ≤ d2 f x a := by
  -- Periodicity makes the second difference constant on the ray.
  apply neg_nonpos.mp
  refine nat_curvature_nonpos (fun n => -f (a + n • x)) _ ?_ ⟨0, fun _ => neg_nonpos.mpr (hf _)⟩
  intro n
  have step := h.nsmul (n + 1) a
  rw [along_ray] at step
  linarith only [step]

/--
If x, y have constant second differences then along x, the
second difference for x+y does not change.
-/
private theorem diagonal (hx : ∀ a b, d2 f x a = d2 f x b) (hy : ∀ a b, d2 f y a = d2 f y b)
    : Periodic (d2 f (x + y)) x := by
  intro a
  have h := hx (a + x + y) (a - y)
  have k := hy (a + x) a
  unfold d2 at *
  rw [show a + x + y + x = a + x + (x + y) by abel, show a + x + y - x = a + y by abel,
      show a - y + x = a + x - y by abel, show a - y - x = a - (x + y) by abel]
    at h
  rw [show a + x - (x + y) = a - y by abel, ← add_assoc a x y]
  linarith

theorem d2_add_nonneg
    (hf : ∀ a, 0 ≤ f a) (hx : ∀ a b, d2 f x a = d2 f x b) (hy : ∀ a b, d2 f y a = d2 f y b) (a : G)
    : 0 ≤ d2 f (x + y) a := by
  apply d2_nonneg_of_periodic hf
  apply (diagonal hx hy).add_period
  rw [add_comm]
  exact diagonal hy hx

end Group

section Free

variable {ι : Type*} {f : FreeAbelianGroup ι → ℝ}

/-- A function on words is constant if every generator is a period. -/
theorem constant_of_periodic {α : Type*} {g : FreeAbelianGroup ι → α}
    (h : ∀ i, Periodic g (FreeAbelianGroup.of i)) (a b) : g a = g b := by
  have hp (x) : Periodic g x := by
    induction x using FreeAbelianGroup.induction_on with
    | zero =>
      intro a
      rw [add_zero]
    | of i => exact h i
    | neg _ ih => exact ih.neg
    | add _ _ hx hy => exact hx.add_period hy
  simpa using hp (a - b) b

theorem d2_constant
    (hf : ∀ a, 0 ≤ f a)
    (h : ∀ i a b, d2 f (FreeAbelianGroup.of i) a = d2 f (FreeAbelianGroup.of i) b) (x)
    : ∀ a b, d2 f x a = d2 f x b := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp only [d2_zero, implies_true]
  | of i => exact h i
  | neg i ih =>
    intro a b
    rw [d2_neg, d2_neg]
    exact ih a b
  | add x y hx hy =>
    apply constant_of_periodic
    intro i
    apply periodic_of_concave (d2_add_nonneg hf hx hy)
    intro a
    -- The generator curvature is constant, hence periodic along the diagonal.
    have hp : Periodic (d2 f (FreeAbelianGroup.of i)) (x + y) := fun b => h i _ b
    rw [d2_comm, d2_of_periodic hp]

theorem para_second
    (hf : ∀ a, 0 ≤ f a)
    (h : ∀ i a b, d2 f (FreeAbelianGroup.of i) a = d2 f (FreeAbelianGroup.of i) b)
    : Para (fun x => d2 f x 0 / 2) := by
  intro x y
  have h₁ := d2_constant hf h y x 0
  have h₂ := d2_constant hf h y (-x) 0
  simp only [d2, zero_add, zero_sub] at h₁ h₂ ⊢
  rw [show -x + y = -(x - y) by abel, show -x - y = -(x + y) by abel] at h₂
  rw [two_smul]
  linarith

end Free

end OAI.NumberTheory.BSD.RADCOM.C11.Gram
