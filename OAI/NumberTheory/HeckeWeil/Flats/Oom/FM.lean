/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public meta import Lean
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Affine expressions and literals used by the arithmetic rule templates. -/

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom

noncomputable section

public def dotZ : ℝ := 0
public def dotU : ℝ := 1
public def dot (k : Int) (x y : ℝ) : ℝ := k * x + y

public def Holds (strict : Bool) (p : ℝ) : Prop := if strict then p > 0 else p ≥ 0

public theorem dot_eq (k : Int) (x y : ℝ) : dot k x y = k * x + y := by simp [dot]
public theorem dotZ_eq : dotZ = 0 := by simp [dotZ]
public theorem dotU_eq : dotU = 1 := by simp [dotU]

public def Miss (s : Bool) (p : ℝ) : Prop := ¬ Holds s p

public theorem miss_false (p : ℝ) : Miss false p ↔ p < 0 := by simp [Miss, Holds]
public theorem miss_true (p : ℝ) : Miss true p ↔ p ≤ 0 := by simp [Miss, Holds]

end

public meta section
namespace FM
open Lean

def reflOf (tp : Name) (x : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst tp) x
def ok := reflOf ``Bool (toExpr true)

end FM
end
end OAI.NumberTheory.HeckeWeil.Flats.Oom
