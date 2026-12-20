/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.VolAPI

/-!
# API: row fees for finite hubs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open Filter
open scoped Classical

namespace Price
variable {K R : Type} [Field K] {C : Tariff K}

/-- Hub price in ℝ with extra scores on rows. -/
def feeReal (P : Price Site C) (r : ℝ) [Finite R]
    (g : Gen K R) (J : ℝ) (w : R → ℝ) : ℝ :=
  P.scoreReal (g.place r (hub J)) (fun i => w i.1 + g.s i.2) g.tensor

end Price

end OAI.NumberTheory.HeckeWeil.T
