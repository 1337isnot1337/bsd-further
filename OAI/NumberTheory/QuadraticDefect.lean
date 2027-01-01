/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination

/-!
# The obstruction to integral polarization

For a function vanishing at zero, the parallelogram law forces square scaling
on every cyclic subgroup.
The obstruction to additivity of the polar is symmetric, is killed by two
and depends only on the three arguments modulo doubles.
-/

@[expose] public section

namespace OAI.NumberTheory.QuadraticDefect

variable {G A : Type*} [AddCommGroup G] [AddCommGroup A]

/-- The third difference at zero of a normalized function. -/
def cubeDefect (f : G → A) (x y z : G) : A :=
  f (x + y + z) + (f x + f y + f z) - (f (x + y) + f (y + z) + f (z + x))

variable {f : G → A}

theorem cubeDefect_eq_zero_iff (x y z : G) :
    cubeDefect f x y z = 0 ↔
      QuadraticMap.polar f (x + y) z = QuadraticMap.polar f x z + QuadraticMap.polar f y z := by
  rw [cubeDefect, sub_eq_zero, QuadraticMap.polar_add_left_iff]

theorem cubeDefect_swap (x y z : G) : cubeDefect f x y z = cubeDefect f y x z := by
  unfold cubeDefect
  rw [add_comm y x, add_comm z y, add_comm z x]
  abel

theorem cubeDefect_rotate (x y z : G) : cubeDefect f x y z = cubeDefect f y z x := by
  unfold cubeDefect
  rw [add_assoc x y z, add_comm x (y + z)]
  abel

variable (p : ∀ x y, f (x + y) + f (x - y) = (2 : ℕ) • (f x + f y))
include p

theorem para_neg (h0 : f 0 = 0) (x : G) : f (-x) = f x := by
  have h := p 0 x
  rw [zero_add, zero_sub, h0, zero_add, two_smul] at h
  exact add_left_cancel h

/-- On multiples of a fixed point the law is a second order recurrence. -/
theorem para_nsmul (h0 : f 0 = 0) (n : ℕ) (x : G) : f (n • x) = (n ^ 2) • f x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp
  | more n hn hs =>
    have prev : (n + 1) • x - x = n • x := by
      rw [succ_nsmul, add_sub_cancel_right]
    have step := p ((n + 1) • x) x
    rw [← succ_nsmul, prev, hn, hs] at step
    have squares : (n + 2) ^ 2 + n ^ 2 = 2 * ((n + 1) ^ 2 + 1) := by ring
    exact add_right_cancel (step.trans (by
      rw [← add_smul, squares, mul_smul, add_smul, one_smul]))

theorem para_zsmul (h0 : f 0 = 0) (n : ℤ) (x : G) : f (n • x) = (n ^ 2) • f x := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, ← Int.natCast_pow, natCast_zsmul, para_nsmul p h0]
  | negSucc n =>
    rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) from rfl, neg_smul, para_neg p h0, neg_sq,
      natCast_zsmul, ← Int.natCast_pow, natCast_zsmul, para_nsmul p h0]

/-- The two expansions of the triple sum determine twice the defect. -/
theorem two_cubeDefect (x y z : G) : (2 : ℕ) • cubeDefect f x y z = 0 := by
  have h₁ := p (x + y) z
  have h₂ := p (x + z) y
  have h₃ := p x (y - z)
  have h₄ := p y z
  rw [add_right_comm x z] at h₂
  rw [← add_sub_assoc, sub_sub_eq_add_sub] at h₃
  unfold cubeDefect
  rw [add_comm z x]
  simp only [two_smul] at h₁ h₂ h₃ h₄ ⊢
  linear_combination (norm := abel) h₁ + h₂ - h₃ - h₄ - h₄

theorem cubeDefect_of_injective (inj : Function.Injective fun a : A => a + a)
    (x y z : G) : cubeDefect f x y z = 0 := by
  apply inj
  simpa only [two_smul, add_zero] using two_cubeDefect p x y z

/-- Taking two differences cancels the constant term of the parallelogram law. -/
theorem cubeDefect_add_double (x y z t : G) :
    cubeDefect f x y (z + (t + t)) = cubeDefect f x y z := by
  have step (u : G) : f (u + (t + t)) + f u = (2 : ℕ) • (f (u + t) + f t) := by
    simpa only [← add_assoc, add_sub_cancel_right] using p (u + t) t
  have mid := two_cubeDefect p x y (z + t)
  unfold cubeDefect at mid ⊢
  rw [add_comm (z + t) x, ← add_assoc (x + y) z t, ← add_assoc y z t, ← add_assoc x z t] at mid
  rw [add_comm (z + (t + t)) x, add_comm z x, ← add_assoc (x + y) z,
    ← add_assoc y z, ← add_assoc x z]
  have h₁ := step (x + y + z)
  have h₂ := step z
  have h₃ := step (y + z)
  have h₄ := step (x + z)
  have base := two_cubeDefect p x y z
  unfold cubeDefect at base
  rw [add_comm z x] at base
  simp only [two_smul] at h₁ h₂ h₃ h₄ mid base
  linear_combination (norm := abel) h₁ + h₂ - h₃ - h₄ + mid - base

theorem cubeDefect_on_reps (x y z u v w : G) :
    cubeDefect f (x + (u + u)) (y + (v + v)) (z + (w + w)) = cubeDefect f x y z := by
  rw [cubeDefect_add_double p, cubeDefect_rotate, cubeDefect_add_double p,
    cubeDefect_rotate, cubeDefect_add_double p, cubeDefect_rotate]

/-- Test the obstruction on any set surjecting onto the quotient by doubles. -/
theorem quadratic_iff_on_reps (h0 : f 0 = 0) (S : Set G)
    (cover : ∀ x, ∃ a ∈ S, ∃ t, x = a + (t + t)) :
    (∃ Q : QuadraticMap ℤ G A, ⇑Q = f) ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, cubeDefect f x y z = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ x _ y _ z _
    exact (cubeDefect_eq_zero_iff x y z).mpr (Q.polar_add_left x y z)
  · intro test
    have additive (x y z : G) :
        QuadraticMap.polar f (x + y) z = QuadraticMap.polar f x z + QuadraticMap.polar f y z := by
      rw [← cubeDefect_eq_zero_iff]
      obtain ⟨a, ha, u, rfl⟩ := cover x
      obtain ⟨b, hb, v, rfl⟩ := cover y
      obtain ⟨c, hc, w, rfl⟩ := cover z
      rw [cubeDefect_on_reps p, test a ha b hb c hc]
    refine ⟨QuadraticMap.ofPolar f ?_ additive ?_, rfl⟩
    · intro n x
      rw [para_zsmul p h0, sq]
    · intro n x y
      let L : G →+ A := AddMonoidHom.mk' (fun t => QuadraticMap.polar f t y)
        (fun a b => additive a b y)
      exact map_zsmul L n x

theorem cubeDefect_repeat (h0 : f 0 = 0) (x y : G) : cubeDefect f x x y = 0 := by
  have h := p (y + x) x
  rw [add_sub_cancel_right, two_smul] at h
  have hd := p x x
  rw [sub_self, h0, add_zero, two_smul] at hd
  unfold cubeDefect
  rw [add_comm (x + x) y, ← add_assoc y, add_comm x y, hd]
  linear_combination (norm := abel) h

theorem cubeDefect_sum (h0 : f 0 = 0) (x y : G) : cubeDefect f x y (x + y) = 0 := by
  -- Modulo doubles the third argument can be replaced by the negative sum.
  have shift := cubeDefect_add_double p x y (-(x + y)) (x + y)
  rw [neg_add_cancel_left] at shift
  rw [shift, cubeDefect, add_neg_cancel, h0, show y + -(x + y) = -x by abel,
    show -(x + y) + x = -y by abel, para_neg p h0, para_neg p h0, para_neg p h0]
  abel

/-- Among the three nonzero representatives, a triple either repeats an
argument or consists of the two generators and their sum. -/
theorem quadratic_two_generators (h0 : f 0 = 0) (a b : G)
    (cover : ∀ x, ∃ s ∈ ({0, a, b, a + b} : Set G), ∃ t, x = s + (t + t)) :
    ∃ Q : QuadraticMap ℤ G A, ⇑Q = f := by
  apply (quadratic_iff_on_reps p h0 _ cover).mpr
  have zero (x y : G) : cubeDefect f 0 x y = 0 := by
    simp only [cubeDefect, h0, zero_add, add_zero]
    abel
  have repeatArg := cubeDefect_repeat p h0
  have sum := cubeDefect_sum p h0 a b
  intro x hx y hy z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
  grind [cubeDefect_swap, cubeDefect_rotate]

/-- Divisibility in the source lets us halve one input of the integral polar.
The value is independent of the chosen half, even with torsion in the target. -/
theorem unique_symmetric_diagonal (h0 : f 0 = 0) (half : ∀ x : G, ∃ t, x = t + t) :
    ∃! B : G → G → A, (∀ x y z, B x (y + z) = B x y + B x z) ∧
      (∀ x y, B x y = B y x) ∧ ∀ x, B x x = f x := by
  choose h hh using half
  have cover (x : G) : ∃ s ∈ ({0} : Set G), ∃ t, x = s + (t + t) :=
    ⟨0, rfl, h x, by rw [zero_add, ← hh]⟩
  have test : ∀ x ∈ ({0} : Set G), ∀ y ∈ ({0} : Set G), ∀ z ∈ ({0} : Set G),
      cubeDefect f x y z = 0 := by
    simp [cubeDefect, h0]
  obtain ⟨Q, hQ⟩ := (quadratic_iff_on_reps p h0 _ cover).mpr test
  subst f
  let B (x y : G) := QuadraticMap.polar Q (h x) y
  have twice (x y : G) : B x y = QuadraticMap.polar Q (h x) (h y) +
      QuadraticMap.polar Q (h x) (h y) := by
    unfold B
    rw [← Q.polar_add_right, ← hh]
  refine ⟨B, ⟨fun x y z => Q.polar_add_right (h x) y z, ?_, ?_⟩, ?_⟩
  · intro x y
    rw [twice x y, twice y x, QuadraticMap.polar_comm Q (h x)]
  · intro x
    rw [twice, Q.polar_self, ← two_smul ℕ, ← mul_smul]
    exact (Q.map_add_self (h x)).symm.trans (congrArg Q (hh x).symm)
  · rintro C ⟨add, symm, diag⟩
    have cross (u v : G) : QuadraticMap.polar Q u v = C u v + C u v := by
      rw [QuadraticMap.polar, ← diag, ← diag u, ← diag v, add, symm (u + v) u,
        symm (u + v) v, add, add, symm v u]
      abel
    funext x y
    change C x y = QuadraticMap.polar Q (h x) y
    rw [cross, symm x y, symm (h x) y, ← add, ← hh]

end OAI.NumberTheory.QuadraticDefect
