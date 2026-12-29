/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Stage
public import OAI.NumberTheory.HeckeWeil.G.Shear
public import OAI.NumberTheory.HeckeWeil.AR.Sun

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Solar maps preserve centering and order -/

open OAI.NumberTheory.HeckeWeil.AR

namespace Bare

variable {P : Type} {ν : P → ℝ} (S : Bare ν) {A : S.F} (v : P)

@[simp] lemma center_R (x : S.X A) : Center (S.R v x) ↔ Center x := by
  unfold Center
  rw [← S.R_ten, (S.solar v).size, (S.solar v).size]

private lemma R_pairStack (x y : S.X A) : S.R v (x ⊕ᵍ y) = S.R v x ⊕ᵍ S.R v y := by
  rw [pairStack_eq, S.R_stack, stack_two]; rfl

private lemma R_shear (x y : S.X A) : S.R v (shear x y) = shear (S.R v x) (S.R v y) := by
  rw [shear, shear, S.R_mix, R_pairStack]

lemma mono : Monotone (S.R (A := A) v) := by
  intro x y h
  rw [← shear_iff, ← S.R_shear, (shear_iff ..).mpr h, R_pairStack]

@[simp] lemma R_zero : S.R v (0 : S.X A) = 0 := (S.solar v).zero
@[simp] lemma R_anchor (s) : S.R v (anchor s : S.X A) = anchor s := (S.solar v).anchor s

variable (x y : S.X A)

lemma R_shift (s) : S.R v (shift x s) = shift (S.R v x) s := (S.solar v).shift x s

@[simp] lemma len_R : len (S.R v x) = len x := (S.solar v).len x
@[simp] lemma size_R : size (S.R v x) = size x := (S.solar v).size x

lemma dev_R : dev (S.R v x) = S.R v (dev x) := by simp [dev, R_shift]

lemma center_dev_R : Center (dev (S.R v x)) := by simp [dev_R, center_dev]

lemma centered_R : Center (shift (S.R v x) (-len x)) := by
  simpa [dev] using S.center_dev_R v x

lemma R_powPt (n : ℕ) : S.R v (powPt x n) = powPt (S.R v x) n := by
  induction n with
  | zero => exact R_zero ..
  | succ n ih => rw [powPt_succ, powPt_succ, R_ten, ih]

end OAI.NumberTheory.HeckeWeil.G.Bare
