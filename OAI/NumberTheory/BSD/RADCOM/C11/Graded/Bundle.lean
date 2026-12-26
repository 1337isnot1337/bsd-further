/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Fil

/-!
# Compatibility with finite sums and amplification
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil

variable {C : Sheet} {γ : Type} [Finite γ] {ι : Type*} [Finite ι]

/--
`g` presents a direct sum of `f i`, with compatible biproduct structures
`a` on bases and `b` on graded objects. The inclusions respect the grading.
For the projections it suffices to check the lower cuts.
-/
structure Bundle (f : ι → C.Fil γ) (g : C.Fil γ) (a b : C.Stack ι) : Prop where
  total : g.Valid
  base : a.total = g.base
  gr : b.total = g.gr
  inc (i) : (f i).Over g (a.inc i) (b.inc i)
  pr_lo (i) (k) : (a.pr i).map (g.lo k) ≤ (f i).lo k

/-- `g` is an amplification of `f`. -/
structure Amp (f g : C.Fil γ) (a b : C.Stack ι) : Prop extends Bundle (fun _ => f) g a b where
  src : f.Valid

end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
