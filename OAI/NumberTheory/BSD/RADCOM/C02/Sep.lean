/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Real

/-- Linear action on `k` blocks of `D` coordinates over ℚ. -/
abbrev Mixer (k D : ℕ) := ((Fin k × Fin D) → ℚ) ≃ₗ[ℚ] ((Fin k × Fin D) → ℚ)

/-- One of the matrix tests. -/
structure Test (D : ℕ) where
  k : ℕ
  [ne : NeZero k]
  le : k ≤ D
  g : Mixer k D

attribute [instance] Test.ne

/-- Transposition on two indices of equal size. -/
def transpose (D : ℕ) : Mixer D D where
  toFun v ij := v ij.swap
  invFun v ij := v ij.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end OAI.NumberTheory.BSD.RADCOM.Sep

namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open OAI.NumberTheory.BSD.RADCOM.Sep

variable {D k : ℕ}

abbrev Gate (D : ℕ) := (Fin D → ℚ) ≃ₗ[ℚ] (Fin D → ℚ)

def localGates (b : Fin k → Gate D) : Mixer k D where
  toFun v := fun (i, a) => b i (fun j => v (i, j)) a
  invFun v := fun (i, a) => (b i).symm (fun j => v (i, j)) a
  map_add' x _ := funext fun (i, a) => congrFun ((b i).map_add (fun j => x (i, j)) _) a
  map_smul' c x := funext fun (i, a) => congrFun ((b i).map_smul c (fun j => x (i, j))) a
  left_inv x := funext fun (i, a) => congrFun ((b i).symm_apply_apply (fun j => x (i, j))) a
  right_inv x := funext fun (i, a) => congrFun ((b i).apply_symm_apply (fun j => x (i, j))) a

def copyGate (b : Gate D) : Mixer D D :=
  (transpose D).trans ((localGates fun _ => b).trans (transpose D))

def phase (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

def signGate (a : Fin D → ZMod 2) : Gate D where
  toFun v i := phase (a i) * v i
  invFun v i := phase (a i) * v i
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..
  left_inv v := funext fun i => by dsimp [phase]; split <;> simp
  right_inv v := funext fun i => by dsimp [phase]; split <;> simp

def signsMixer (a : Fin k → Fin D → ZMod 2) : Mixer k D :=
  localGates (signGate ∘ a)

structure Words (D : ℕ) where
  m : ℕ
  equiv : Fin D ≃ (Fin m → ZMod 2)

def Words.bit (w : Words D) (i j : Fin D) : ZMod 2 := ∑ t, w.equiv i t * w.equiv j t

def Words.diagonal (w : Words D) : Mixer D D := signsMixer w.bit

end OAI.NumberTheory.BSD.RADCOM.Permutations

namespace OAI.NumberTheory.BSD.RADCOM.Sep
open Real

/-- Separation request. -/
structure Request where
  /-- Tolerance is 1/(p+1). -/
  p : ℕ
  D : ℕ
  ge : 2 ≤ D
  w : Permutations.Words D
  tests : Fin 2 → Test D
  shape : ∃ n : ℕ, D = 2 ^ n ∧ ∀ i, ∃ t : ℕ, (tests i).k = 2 ^ t ∧ 10 ^ 14 * t ≤ n

def Request.width (r : Request) : ℕ := r.D * 2 ^ (r.D.log2 / 10 ^ 14)

lemma Request.width_ge (r : Request) : r.D ≤ r.width :=
  Nat.le_mul_of_pos_right _ (by positivity)

instance (r : Request) : NeZero r.D := ⟨by have := r.ge; omega⟩

abbrev eps (p : ℕ) : ℝ := 1 / (p + 1)

def fee (D k : ℕ) : ℝ := 9 * √(log k / log D)

/--
Numerical inequalities for the displacement of repeats of a flag
in the separating property, in metric stages.
-/
structure Meets (r : Request) (displ : ∀ k : ℕ, [NeZero k] → Mixer k r.D → ℝ) : Prop where
  upper (i) : displ (r.tests i).k (r.tests i).g ≤ eps r.p + fee r.D (r.tests i).k
  lower : 4e-9 ≤ displ r.D r.w.diagonal

end OAI.NumberTheory.BSD.RADCOM.Sep
