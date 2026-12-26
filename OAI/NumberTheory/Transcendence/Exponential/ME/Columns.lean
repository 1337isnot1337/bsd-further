/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.Complex.Exponential

/-! # Eisenstein series for elliptic interpolation

The formal series and the analytic expansions use the same Fourier coefficients.
The disk series for E₂ also gives the weight-two term in the Serre derivative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

/-- Fourier coefficients of E₂, E₄, E₆, parameterized by power and multiplier. -/
def eisCoeff (p : ℕ) (c : ℤ) (n : ℕ) : ℤ := if n = 0 then 1 else c * ArithmeticFunction.sigma p n

def eis (p : ℕ) (c : ℤ) (q : ℂ) : ℂ := ∑' n : ℕ, eisCoeff p c n * q ^ n

abbrev eq2 := eis 1 (-24)

end OAI.NumberTheory.Transcendence.Exponential.ME
