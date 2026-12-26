/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Cost
public import OAI.NumberTheory.HeckeWeil.AR.Scores
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.JM

open AR MeasureTheory

variable {X : Type*} [Flags X]

/-- Pairing with an indicator. -/
def value (x : Obj X) (p : X) : ℝ := pair (ind x) p

variable [CutTheory X]

theorem value_anchor (x : Obj X) (t : ℝ) : value x (anchor t) = t * len x := by simp [value]

variable [ScoreTheory X]

/-- Integrate the difference of the two level ranks. At levels `s ≤ 0`,
subtract the difference of the full ranks as well. -/
private theorem value_sub (x y : Obj X) (p q : X)
    : value x p - value y q = ∫ s, (len (x ⊓ cut p s) - len (y ⊓ cut q s)) -
        if s ≤ 0 then len x - len y else 0 := by
  rw [value, value, pair_comm (ind x), pair_comm (ind y)]
  rw [← integral_layer_pair p, ← integral_layer_pair q,
    ← integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..)]
  congr 1
  funext s
  simp only [layer, pair_ind, top_inf_eq]
  rw [inf_comm (cut p s), inf_comm (cut q s), sub_sub_sub_comm, ite_sub_ite, sub_self]

theorem joinBill (x : Obj X) (p : X) (t : ℝ)
    : value (cut p t ⊔ x) p - value (cut p t) p
      = value x (p ⊓ anchor t) - t * len (x ⊓ cut p t) := by
  -- The same rank identity handles the correction and each level at or below t.
  have rank (y : Obj X) : len (cut p t ⊔ y) - len (cut p t) = len y - len (y ⊓ cut p t) := by
    rw [sup_comm, ← gap_eq_sup, gap_eq]
  rw [← value_anchor, value_sub, value_sub, rank]
  congr 1
  funext s
  rw [sub_left_inj]
  rw [cut_inf, cut_anchor]
  split
  next h =>
    have le := antitone_cut p h
    rw [sup_inf_assoc_of_le x le, inf_eq_left.mpr le, rank (x ⊓ cut p s)]
    rw [inf_assoc, inf_eq_right.mpr le, inf_top_eq, inf_top_eq]
  next h =>
    have le := antitone_cut p (le_of_not_ge h)
    rw [inf_eq_right.mpr (le.trans le_sup_left), inf_eq_right.mpr le]
    simp

/-- Scope of the supporting property (used with augmented costs). -/
structure Supports (g : Obj X → WithTop ℝ) (p : X) : Prop where
  submod : Submod g
  support (x : Obj X) : (↑(- value x p) : WithTop ℝ) ≤ g x
  equal (t : ℝ) : g (cut p t) = ↑(- value (cut p t) p)

namespace Supports

variable {p : X} {g : Obj X → WithTop ℝ}
variable (h : Supports g p)
include h

theorem drop (x : Obj X) (t : ℝ)
    : g (x ⊓ cut p t) ≤ g x + ↑(value x (p ⊓ anchor t) - t * len (x ⊓ cut p t)) := by
  have ineq := (add_le_add_right (h.support (cut p t ⊔ x)) _).trans (h.submod (cut p t) x)
  rw [inf_comm, h.equal] at ineq
  refine (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp (ineq.trans ?_)
  rw [← joinBill, add_assoc, ← WithTop.coe_add, sub_add_eq_add_sub, add_neg_cancel, zero_sub,
    add_comm]

end Supports

end OAI.NumberTheory.HeckeWeil.JM
