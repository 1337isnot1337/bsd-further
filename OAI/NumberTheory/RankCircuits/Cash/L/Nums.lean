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
    (px : Holds .gt x)
    (h : MulOK t y x) (g : Diff l m n) :
    Link t n := by
  unfold Link at *
  rw [diffEq g, ← a, logMul h (ne_of_gt px), b, add_sub_cancel_right]

noncomputable def cn (n : Nat) : K := leaf ⟨n,0,0⟩ eps
noncomputable def boundQ (p d : Nat) : K := leaf ⟨p,0,d⟩ eps

omit [Law K] in
theorem cnPos {n : Nat} (h : Nat.ble 1 n) : 0 < (cn n : K) :=
  hpos (K := K) ⟨n, 0, 0⟩ h

/-- Both endpoints of the log 2 interval in the solver's reduced rational form. -/
theorem log2Bounds {m : K} (h : Link (cn 2) m) :
    boundQ 34657359 49999999 < m ∧ m < boundQ 69314719 99999999 := by
  rw [← h, cn, ← normNat]
  have bounds := Law.two (K := K)
  norm_num [boundQ, leaf, val, eps] at bounds ⊢
  exact bounds

theorem log2Upper (m d : K) (h : Link (cn 2) m)
    (g : Diff (boundQ 69314719 99999999) m d) :
    Holds .gt d :=
  g.holds (log2Bounds h).2

theorem log2Lower (m d : K) (h : Link (cn 2) m)
    (g : Diff m (boundQ 34657359 49999999) d) :
    Holds .gt d :=
  g.holds (log2Bounds h).1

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

/-- Extend a log sum by a generator power, checking positivity of the new product. -/
theorem linkFactor (x n k : Nat) (l s : K)
    (hx : Link (cn x) l) (add : AddOK l (logTerm n k) s)
    (pos : Nat.ble 1 (x * pow3 n k)) :
    Link (cn (x * pow3 n k)) s := by
  rw [← add, ← hx, ← linkPower n k]
  have mul : MulOK (cn x : K) (cn (pow3 n k)) (cn (x * pow3 n k)) := by
    simp only [MulOK, cn, ← normNat, Nat.cast_mul]
  exact logMul mul (cnPos (K := K) pos).ne'

theorem numCmp (x y a b : Nat) (d : K)
    (e : Diff (logTerm y b) (logTerm x a) d)
    (pos : Nat.ble 1 (pow3 x a)) (lt : Nat.ble (pow3 x a + 1) (pow3 y b)) :
    Holds .gt d := by
  apply e.holds
  rw [← linkPower x a, ← linkPower y b]
  apply Law.strict
  · exact cnPos pos
  · simp only [cn, ← normNat]
    exact Nat.cast_lt.mpr (Nat.le_of_ble_eq_true lt)
