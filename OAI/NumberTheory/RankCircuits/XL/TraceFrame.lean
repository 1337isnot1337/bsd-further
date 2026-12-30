/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Recovering a normalized two-dimensional representation from traces

Left multiplication by the sign matrix changes the trace from the sum of the diagonal
entries to their difference. The failure of each diagonal entry to be multiplicative
then gives an ordered product of off-diagonal entries.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.XL.TraceFrame

open scoped Matrix

variable {G R : Type*} [Mul G] [Ring R]

/-- The first diagonal projection, with `u` playing the role of one half. -/
def A (t : G → R) (c : G) (u : R) (x : G) : R := (t x + t (c * x)) * u

/-- The second diagonal projection, with `u` playing the role of one half. -/
def D (t : G → R) (c : G) (u : R) (x : G) : R := (t x - t (c * x)) * u

/-- The defect of multiplicativity of `f` at the ordered pair `(x, y)`. -/
def δ (f : G → R) (x y : G) : R := f (x * y) - f x * f y

variable (V : G → Matrix (Fin 2) (Fin 2) R) (t : G → R) (c : G)
    (m : ∀ x y, V (x * y) = V x * V y) (tr : ∀ x, t x = (V x).trace)
    (s : V c = !![1, 0; 0, -1])

include m tr s

/-- The reflected trace measures the difference of the diagonal entries. -/
theorem reflect (x : G) : t (c * x) = V x 0 0 - V x 1 1 := by
  rw [tr, m, s, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

variable (u : R) (hu : 2 * u = 1)

include hu

theorem A_eq (x : G) : A t c u x = V x 0 0 := by
  rw [A, reflect V t c m tr s, tr, Matrix.trace_fin_two]
  rw [sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero]
  rw [← mul_two, mul_assoc, hu, mul_one]

theorem D_eq (x : G) : D t c u x = V x 1 1 := by
  rw [D, reflect V t c m tr s, tr, Matrix.trace_fin_two]
  rw [sub_eq_add_neg (V x 0 0), add_sub_add_left_eq_sub, sub_neg_eq_add]
  rw [← mul_two, mul_assoc, hu, mul_one]

theorem δ_A (x y : G) : δ (A t c u) x y = V x 0 1 * V y 1 0 := by
  simp only [δ, A_eq V t c m tr s u hu, m, Matrix.mul_apply, Fin.sum_univ_two]
  exact add_sub_cancel_left _ _

theorem δ_D (x y : G) : δ (D t c u) x y = V x 1 0 * V y 0 1 := by
  simp only [δ, D_eq V t c m tr s u hu, m, Matrix.mul_apply, Fin.sum_univ_two]
  exact add_sub_cancel_right _ _

/-- Normalizing the upper entry at `h` makes the second defect read off the lower entry.
The first defect recovers the upper entry by right multiplication by `v`. -/
theorem recover (h : G) (b : V h 0 1 = 1) (v : R) (hv : δ (A t c u) h h * v = 1)
    (g : G) :
    !![A t c u g, δ (A t c u) g h * v; δ (D t c u) g h, D t c u g] = V g := by
  rw [δ_A V t c m tr s u hu, b, one_mul] at hv
  rw [δ_A V t c m tr s u hu, mul_assoc, hv, mul_one]
  rw [δ_D V t c m tr s u hu, b, mul_one]
  rw [A_eq V t c m tr s u hu, D_eq V t c m tr s u hu]
  exact (Matrix.eta_fin_two (V g)).symm

end OAI.NumberTheory.RankCircuits.XL.TraceFrame
