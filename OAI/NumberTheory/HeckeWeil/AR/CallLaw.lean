/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Call
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open MeasureTheory Set
open scoped ENNReal unitInterval

/-- Scalar transform with strike s. -/
def strike (μ : Measure ℝ) (s : ℝ) : ℝ := ∫ t, max (t - s) 0 ∂μ

variable {X : Type*} [WBT X]

/-- Displacement distribution (from `x` to `y`), specified by its calls. -/
def displ (x y : X) : Measure ℝ :=
  Classical.epsilon fun μ =>
    IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧ ∀ s, call x y s = strike μ s

/-- Twice the total area of calls in both directions on positive strikes. -/
def area (x y : X) : ℝ := 2 * ∫ s in Ioi 0, call x y s + call y x s

end OAI.NumberTheory.HeckeWeil.AR
