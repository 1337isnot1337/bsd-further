/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Walsh shear identities
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open scoped BigOperators
open OAI.NumberTheory.BSD.RADCOM.Sep
namespace Words

variable {D : ℕ} (w : Words D)

def plus (i j : Fin D) : Fin D := w.equiv.symm (w.equiv i + w.equiv j)

theorem plus_comm (i j) : w.plus i j = w.plus j i := by rw [plus, plus, add_comm]

theorem plus_cancel (i j) : w.plus i (w.plus i j) = j := by
  apply w.equiv.injective
  simp only [plus, Equiv.apply_symm_apply]
  ext t
  exact (show ∀ a b : ZMod 2, a + (a + b) = b by decide) (w.equiv i t) (w.equiv j t)

def H (i j : Fin D) : ℚ := phase (w.bit i j)

theorem H_comm (i j) : w.H i j = w.H j i := by simp only [H, bit, mul_comm]

theorem H_self (i j) : w.H i j * w.H i j = 1 := by rw [H, phase]; split <;> simp

private theorem eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem H_plus (i j k) : w.H (w.plus i j) k = w.H i k * w.H j k := by
  have p (a b : ZMod 2) : phase (a + b) = phase a * phase b := by
    rcases eq_zero_or_one a with rfl | rfl <;> rcases eq_zero_or_one b with rfl | rfl
      <;> simp [phase, show (1 : ZMod 2) + 1 = 0 by decide]
  simp only [H, bit, plus, Equiv.apply_symm_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, p]

theorem orth (i j) : ∑ k, w.H k i * w.H k j = if i = j then (D : ℚ) else 0 := by
  by_cases e : i = j
  · subst j; simp [w.H_self]
  have ne : w.equiv i ≠ w.equiv j := w.equiv.injective.ne e
  obtain ⟨t, ht⟩ := Function.ne_iff.mp ne
  let v := w.equiv.symm (Pi.single t 1)
  have s (x) : w.H v x = phase (w.equiv x t) := by simp [H, bit, v, Pi.single_apply]
  have st : w.H v i * w.H v j = -1 := by
    rw [s, s]
    rcases eq_zero_or_one (w.equiv i t) with a | a
      <;> rcases eq_zero_or_one (w.equiv j t) with b | b <;> simp [a, b, phase] at ht ⊢
  rw [ite_eq_right e, ← neg_eq_self, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Function.Involutive.toPerm (w.plus v) (w.plus_cancel v)) _ _ fun k => ?_
  change _ = w.H (w.plus v k) i * w.H (w.plus v k) j
  rw [H_plus, H_plus, mul_mul_mul_comm, st, neg_one_mul]

def walshMap : (Fin D → ℚ) →ₗ[ℚ] (Fin D → ℚ) where
  toFun f i := ∑ j, w.H i j * f j
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem walshMap_inj : Function.Injective w.walshMap := by
  have e (f : Fin D → ℚ) (i) : ∑ k, w.H k i * w.walshMap f k = D * f i := by
    change (∑ k, w.H k i * ∑ j, w.H k j * f j) = _
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, w.orth]
  intro f g h
  funext i
  have : 0 < D := i.pos
  apply mul_left_cancel₀ (show (D : ℚ) ≠ 0 by positivity)
  rw [← e, ← e, h]

def walsh : Gate D :=
  LinearEquiv.ofBijective w.walshMap
    ⟨w.walshMap_inj, LinearMap.injective_iff_surjective.mp w.walshMap_inj⟩

def rowH : Mixer D D := localGates fun _ => w.walsh
def copyH : Mixer D D := copyGate w.walsh

def rowAdd : Mixer D D where
  toFun v := fun (i, j) => v (i, w.plus i j)
  invFun v := fun (i, j) => v (i, w.plus i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun (i, j) => congrArg (fun k => v (i, k)) (w.plus_cancel i j)
  right_inv v := funext fun (i, j) => congrArg (fun k => v (i, k)) (w.plus_cancel i j)

def copyAdd : Mixer D D := (transpose D).trans (w.rowAdd.trans (transpose D))

theorem swap : w.copyAdd.trans (w.rowAdd.trans w.copyAdd) = transpose D := by
  refine LinearEquiv.ext fun f => funext fun (i, j) => ?_
  change f (w.plus (w.plus (w.plus j i) j) (w.plus j i), w.plus (w.plus j i) j) = f (j, i)
  rw [plus_comm _ _ j, plus_cancel, plus_comm _ j i, plus_cancel]

theorem row_conj : w.diagonal.trans w.rowH = w.rowH.trans w.rowAdd := by
  refine LinearEquiv.ext fun f => funext fun (i, j) => ?_
  change (∑ t, w.H j t * (w.H i t * f (i, t))) = ∑ t, w.H (w.plus i j) t * f (i, t)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [H_plus]
  ring

theorem copy_conj : w.diagonal.trans w.copyH = w.copyH.trans w.copyAdd := by
  refine LinearEquiv.ext fun f => funext fun (i, j) => ?_
  change (∑ t, w.H i t * (w.H t j * f (t, j))) = ∑ t, w.H (w.plus j i) t * f (t, j)
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [H_plus, H_comm _ t j]
  ring

end Words
end OAI.NumberTheory.BSD.RADCOM.Permutations
