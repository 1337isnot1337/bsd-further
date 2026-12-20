module
public import OAI.NumberTheory.RankCircuits.XL.EC.WindCore
public import Mathlib.Algebra.Polynomial.Derivative

/- Arithmetic portions of the remaining six calls in Endgame, Grotto and Turn. -/
public section
namespace ArithmeticChecks
open Polynomial

variable {F : Type} [Field F]

lemma twist (a b d : F) (nd : d ≠ 0) (h : 4*a^3+27*b^2 ≠ 0) :
    4*(d^2*a)^3+27*(d^3*b)^2 ≠ 0 := by
  kron_ideal [nd,h]

lemma fixed (z : F) (fpow : z^5 = 1) :
    1+2*(z^4+(z^4)^4) = 1+2*(z+z^4) := by
  kron_ideal [fpow]

lemma root (z : F) (fpow : z^5 = 1) (fnon : z ≠ 1) :
    (1+2*(z+z^4))^2 = 5 := by
  kron_ideal [fpow,fnon]

lemma flip (z : F) (fpow : z^5 = 1) (fnon : z ≠ 1) :
    1+2*(z^2+(z^2)^4) = -(1+2*(z+z^4)) := by
  kron_ideal [fpow,fnon]

variable [CharZero F]

lemma cubic (s z : F) (hn : s ≠ 0) :
    (X^3 - C s).eval z = 0 → (derivative (X^3 - C s)).eval z ≠ 0 := by
  simp
  intro h
  constructor <;> kron_ideal [hn,h]

lemma quartic (a b z : F) (hn : -16*(4*a^3+27*b^2) ≠ 0) :
    (X^4 + (C (18*a) * X^2 + C (108*b)*X - C (27*a^2))).eval z = 0 →
    (derivative (X^4 + (C (18*a) * X^2 + C (108*b)*X - C (27*a^2)))).eval z ≠ 0 := by
  simp [derivative_pow]
  intro h
  kron_ideal [hn,h]

#print axioms twist
#print axioms fixed
#print axioms root
#print axioms flip
#print axioms cubic
#print axioms quartic
