/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Normalized Gaussian mean width

Small definition module. Generalizes the existing `OAI.NumberTheory.Transcendence.Tensor.Flat.width`;
cf. also the existing `SpectralBooks.meanWidth` on nonempty configurations in
`OAI/LinearAlgebra/SpectralBooks/Width.lean`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.TensorRate

open ProbabilityTheory
open scoped RealInnerProductSpace Classical

/--
Gaussian mean width, normalized to return the length on a segment.
Returns zero also on the empty set. The measure uses the Borel sets of `E`.
-/
noncomputable def width
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Finset E)
    : ℝ :=
  letI := borel E
  if h : S.Nonempty then
    Real.sqrt (2 * Real.pi) * (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian E)
  else
    0

end OAI.NumberTheory.Transcendence.TensorRate
