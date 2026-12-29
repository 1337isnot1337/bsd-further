/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Cash.L.Law
import Mathlib.Tactic.NormNum

/-! Numerical lemmas for log bounds and rational multiplicative dependencies. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Proof

attribute [local instance] Setup.f Setup.o

universe u

variable {K : Type u} [Setup K]
local instance : IsStrictOrderedRing K := Setup.h

variable [Law K]
open Law (log)

theorem ratio (x y t l m n : K)
    (a : Link x l) (b : Link y m)
    (pt : Holds .gt t) (py : Holds .gt y)
    (h : MulOK t y x) (g : Diff l m n) :
    Link t n := by
  unfold MulOK at h
  unfold Link at *
  subst x
  rw [diffEq g, ← a, Law.prod t y (ne_of_gt pt) (ne_of_gt py), b, add_sub_cancel_right]

noncomputable def cn (n : Nat) : K := leaf ⟨n,0,0⟩ eps
noncomputable def boundQ (p d : Nat) : K := leaf ⟨p,0,d⟩ eps

theorem log2Upper (m d : K) (h : Link (cn 2) m)
    (g : Diff (boundQ 69314719 99999999) m d) :
    Holds .gt d := by
  unfold Link at h
  rw [diffEq g, ← h, cn, ← normNat]
  apply sub_pos.mpr
  have upper := (Law.two (K := K)).2
  norm_num [boundQ, leaf, val, eps] at upper ⊢
  exact upper

theorem log2Lower (m d : K) (h : Link (cn 2) m)
    (g : Diff m (boundQ 34657359 49999999) d) :
    Holds .gt d := by
  unfold Link at h
  rw [diffEq g, ← h, cn, ← normNat]
  apply sub_pos.mpr
  have lower := (Law.two (K := K)).1
  norm_num [boundQ, leaf, val, eps] at lower ⊢
  exact lower

def pow3 (x n : Nat) : Nat :=
  ((x^(n/4096))^64 * x^(n/64%64))^64 * x^(n%64)

theorem pow3_eq (x n : Nat) : pow3 x n = x^n := by
  unfold pow3
  rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- The solver represents a generator's logarithm by one atom with coefficient one.
Raising the generator to a natural power changes only the coefficient. -/
noncomputable def logTerm (x a : Nat) : K :=
  leaf ⟨a, 0, 0⟩ (pre (Lg (cn x)) 1 eps)

theorem linkPower (x a : Nat) : Link (cn (pow3 x a)) (logTerm x a : K) := by
  unfold Link logTerm Lg cn
  rw [pow3_eq, ← normNat, Nat.cast_pow, log_pow, ← normNat]
  simp [leaf, val, pre, eps]

/-- Extend the logarithm of a positive partial product by a power of a positive generator. -/
theorem linkFactor (x n k : Nat) (l s : K)
    (hx : Link (cn x) l) (add : AddOK l (logTerm n k) s)
    (px : Nat.ble 1 x) (pn : Nat.ble 1 n) :
    Link (cn (x * pow3 n k)) s := by
  rw [← add, ← hx, ← linkPower n k]
  simp only [Link, cn, ← normNat, Nat.cast_mul]
  have xPos : 0 < (x : K) := Nat.cast_pos.mpr (Nat.le_of_ble_eq_true px)
  have nPos : 0 < (n : K) := Nat.cast_pos.mpr (Nat.le_of_ble_eq_true pn)
  rw [pow3_eq, Nat.cast_pow]
  exact Law.prod _ _ xPos.ne' (pow_ne_zero k nPos.ne')

theorem numCmp (x y a b : Nat) (d : K)
    (e : Diff (logTerm y b) (logTerm x a) d)
    (pos : Nat.ble 1 (pow3 x a)) (lt : Nat.ble (pow3 x a + 1) (pow3 y b)) :
    Holds .gt d := by
  rw [diffEq e, ← linkPower x a, ← linkPower y b]
  apply sub_pos.mpr
  apply Law.strict
  · rw [cn, ← normNat]
    exact Nat.cast_pos.mpr (Nat.le_of_ble_eq_true pos)
  · simp only [cn, ← normNat]
    exact Nat.cast_lt.mpr (Nat.le_of_ble_eq_true lt)
