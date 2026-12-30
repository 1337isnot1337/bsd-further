/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # Eisenstein series coefficients for elliptic interpolation

The formal series and the analytic expansions use the same Fourier coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

/-- Fourier coefficients of E₂, E₄, E₆, parameterized by power and multiplier. -/
def eisCoeff (p : ℕ) (c : ℤ) (n : ℕ) : ℤ := if n = 0 then 1 else c * ArithmeticFunction.sigma p n

end OAI.NumberTheory.Transcendence.Exponential.ME
