/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.InputDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Rotor

/-!
# Prefull phase RFs give kernel inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

variable {W : Coh} {S : GoodSet} {G : QGroup} (F : PhaseRF W S G)

/-- The kernel datum on a phase RF tape. -/
@[simps]
def kernel (w : ℝ) : Kernel W G where
  obj := F.fam.T w
  ker := F.ker w
  width := max w 0
  ρ := F.fam.ρ

end OAI.NumberTheory.BSD.RADCOM.PhaseRF
