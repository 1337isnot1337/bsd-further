/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

@[internal] def hexp (x : ℝˢ) : ℝˢ := ★(Real.exp x)
@[internal] def hlog (x : ℝˢ) : ℝˢ := ★(Real.log x)

scoped notation "ℂˢ" => fixed Complex

@[coe, internal] def hcOfReal (x : ℝˢ) : ℂˢ := ★(↑x)
instance : CoeHTCT ℝˢ ℂˢ := ⟨hcOfReal⟩

@[internal] def hnorm {α : Type u} [Norm α] (x : Hy α) : ℝˢ := ★(‖x‖)

@[simp, norm_cast] theorem hcOfReal_inj {x y : ℝˢ} : (x : ℂˢ) = ↑y ↔ x=y := by
  standardize
  simp

@[simp, norm_cast] theorem hcOfReal_zero :
    hcOfReal 0 = 0 := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_one :
    hcOfReal 1 = 1 := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_hintCast (n : ℤˢ) :
    hcOfReal ↑n = ↑n := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_mul (x y : ℝˢ) :
    hcOfReal (x * y) = (x : ℂˢ) * ↑y := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_sub (x y : ℝˢ) :
    hcOfReal (x - y) = (x : ℂˢ) - ↑y := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_div (x y : ℝˢ) :
    hcOfReal (x / y) = (x : ℂˢ) / ↑y := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_neg (x : ℝˢ) :
    hcOfReal (-x) = -(x : ℂˢ) := by standardize; simp

@[simp, norm_cast] theorem hcOfReal_pow (x : ℝˢ) (n : ℕ) :
    hcOfReal (x^n) = (x : ℂˢ)^n := by standardize; simp

end OAI.NumberTheory.RankCircuits.NSA
