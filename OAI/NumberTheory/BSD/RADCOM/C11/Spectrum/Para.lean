/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import OAI.NumberTheory.Amortize
import OAI.NumberTheory.QuadraticDefect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

variable
  {G H V W : Type*}
  [AddCommGroup G] [AddCommGroup H] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Parallelogram identity. -/
def Para (f : G → V) : Prop := ∀ x y, f (x + y) + f (x - y) = (2 : ℝ) • (f x + f y)

/-- Polarization (normalized to agree on diagonal). -/
def polar (f : G → V) (x y : G) : V := (1 / 2 : ℝ) • (f (x + y) - f x - f y)

lemma plus_two_polar (f : G → V) (x y : G) :
    f x + f y + (2:ℝ) • polar f x y = f (x+y) := by
  unfold polar
  module

lemma polar_comm (f : G → V) (x y : G) : polar f x y = polar f y x := by
  unfold polar
  rw [add_comm x, sub_right_comm]

namespace Para

variable {f : G → V}

lemma map (h : Para f) (L : V →ₗ[ℝ] W) : Para (fun x => L (f x)) :=
  fun x y => by simpa using congrArg L (h x y)

lemma comp (h : Para f) (g : H →+ G) : Para (fun x => f (g x)) :=
  fun x y => by dsimp only; rw [map_add, map_sub, h]

lemma zero (h : Para f) : f 0 = 0 := by
  have e := h 0 0
  rw [add_zero, sub_zero] at e
  linear_combination (norm := module) (-1/2:ℝ) • e

private lemma integral (h : Para f) (x y : G) :
    f (x + y) + f (x - y) = (2 : ℕ) • (f x + f y) := by
  rw [h, two_smul, two_smul]

lemma neg (h : Para f) (x : G) : f (-x) = f x :=
  QuadraticDefect.para_neg h.integral h.zero x

lemma polar_self (h : Para f) (x : G) : polar f x x = f x := by
  have e := h x x
  rw [sub_self, h.zero, add_zero] at e
  unfold polar
  rw [e]
  module

lemma cube (h : Para f) (x y z : G) :
    f (x+y+z) = f (x+y) + f (x+z) + f (y+z) - f x - f y - f z := by
  have inj : Function.Injective fun v : V => v + v := by
    intro u v huv
    apply smul_right_injective V (two_ne_zero' ℝ)
    simpa only [two_smul] using huv
  have e := QuadraticDefect.cubeDefect_of_injective h.integral inj x y z
  rw [QuadraticDefect.cubeDefect, sub_eq_zero, add_comm z x] at e
  rw [eq_sub_iff_add_eq.mpr e]
  abel

lemma polar_add_left (h : Para f) (x y z : G) :
    polar f (x+y) z = polar f x z + polar f y z := by
  unfold polar
  rw [h.cube, ← smul_add]
  congr 1
  abel

lemma polar_add_right (h : Para f) (x y z : G) :
    polar f x (y+z) = polar f x y + polar f x z := by
  rw [polar_comm, h.polar_add_left, polar_comm _ y x, polar_comm _ z x]

def polarLeft (h : Para f) (z : G) : G →+ V where
  toFun := fun x => polar f x z
  map_zero' := by simp [polar, h.zero]
  map_add' x y := h.polar_add_left x y z

/-- The polarization as an additive map in its second argument. -/
def polarRight (h : Para f) (z : G) : G →+ V :=
  AddMonoidHom.mk' (polar f z) (h.polar_add_right z)

lemma polar_zero_left (h : Para f) (z : G) :
    polar f 0 z = 0 :=
  map_zero (h.polarLeft z)

lemma polar_zero_right (h : Para f) (z : G) :
    polar f z 0 = 0 :=
  map_zero (h.polarRight z)

lemma polar_neg_left (h : Para f) (x z : G) :
    polar f (-x) z = -polar f x z :=
  map_neg (h.polarLeft z) x

lemma polar_neg_right (h : Para f) (z x : G) :
    polar f z (-x) = -polar f z x :=
  map_neg (h.polarRight z) x

lemma polar_sub_left (h : Para f) (x y z : G) :
    polar f (x - y) z = polar f x z - polar f y z :=
  map_sub (h.polarLeft z) x y

lemma polar_nsmul_right (h : Para f) (n : ℕ) (z x : G) :
    polar f z (n • x) = n • polar f z x :=
  map_nsmul (h.polarRight z) n x

lemma polar_zsmul_left (h : Para f) (n : ℤ) (x z : G) :
    polar f (n • x) z = n • polar f x z :=
  map_zsmul (h.polarLeft z) n x

lemma polar_zsmul_right (h : Para f) (n : ℤ) (z x : G) :
    polar f z (n • x) = n • polar f z x :=
  map_zsmul (h.polarRight z) n x

lemma polar_sum_left (h : Para f) {ι : Type*} (s : Finset ι) (a : ι → G) (z : G) :
    polar f (∑ i ∈ s, (a i)) z = ∑ i ∈ s, polar f (a i) z :=
  map_sum (h.polarLeft z) a s

lemma polar_sum_right (h : Para f) {ι : Type*} (s : Finset ι) (a : ι → G) (z : G) :
    polar f z (∑ i ∈ s, (a i)) = ∑ i ∈ s, polar f z (a i) :=
  map_sum (h.polarRight z) a s

lemma zsmul (h : Para f) (n : ℤ) (x : G) :
    f (n • x) = (n:ℝ)^2 • f x := by
  rw [QuadraticDefect.para_zsmul h.integral h.zero, ← Int.cast_pow, Int.cast_smul_eq_zsmul]

lemma nsmul (h : Para f) (n : ℕ) (x : G) :
    f (n • x) = (n:ℝ)^2 • f x := by
  simpa only [natCast_zsmul, Int.cast_natCast] using h.zsmul (n : ℤ) x

lemma sum (h : Para f) {ι : Type*} (s : Finset ι) (x : ι → G) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, ∑ j ∈ s, polar f (x i) (x j) := by
  rw [← h.polar_self (∑ i ∈ s, x i), h.polar_sum_left]
  simp only [h.polar_sum_right]

section Nonneg

variable {p : G → ℝ}

lemma polar_zero (h : Para p) (hp : ∀ x, 0 ≤ p x) {y} (hy : p y = 0) (x : G) :
    polar p x y = 0 := by
  have nn (z : G) : 0 ≤ polar p z y := by
    refine le_of_amortized (p z / 2) fun n _ => ?_
    have he := hp (z + n • y)
    rw [← plus_two_polar p, h.nsmul, hy, smul_zero, h.polar_nsmul_right,
      nsmul_eq_mul, smul_eq_mul] at he
    linarith
  exact le_antisymm (neg_nonneg.mp ((h.polar_neg_left x y) ▸ nn (-x))) (nn x)

lemma add_null (h : Para p) (hp : ∀ x, 0 ≤ p x) {y} (hy : p y = 0) (x : G) :
    p (x + y) = p x := by
  rw [← plus_two_polar p, h.polar_zero hp hy, smul_zero, hy, add_zero, add_zero]

lemma eq_of_sub_null (h : Para p) (hp : ∀ x, 0 ≤ p x) {x y} (hy : p (x-y) = 0) :
    p x = p y := by
  simpa using h.add_null hp hy y

end Nonneg

end Para

end OAI.NumberTheory.BSD.RADCOM.C11
