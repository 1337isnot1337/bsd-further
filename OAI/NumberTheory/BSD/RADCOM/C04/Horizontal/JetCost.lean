/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.UnaryAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Rows
public import OAI.NumberTheory.BSD.RADCOM.Rank.FMeet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace Curve
variable (E : Curve)

/-- Jet prefix matrix using global rows at P over F, prescribed
to be well-adapted at good primes in S. -/
def jetMat (F : NF) (S : Finset Nat.Primes) (w : ℝ) (P : E.Point KB) (b : ℝ) :
    (Mold.unary w).Mat (.unary b) :=
  fun _ => cutRows _ (E.jetRows F P S _)

def jetCostC : ℝ := 2 * E.jetC + 1

theorem jetCostC_pos : 0 < E.jetCostC :=
  add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two E.jetC_nonneg) zero_lt_one

/-- For 0<b≤w. -/
def jetCost (w : ℝ) (P : E.Point KB) (b : ℝ) : ℝ :=
  w * E.height P + E.jetCostC * b * Real.log (2 * w / b)

end Curve

end OAI.NumberTheory.BSD.RADCOM
