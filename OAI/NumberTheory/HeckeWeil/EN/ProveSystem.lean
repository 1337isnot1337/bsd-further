/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.HNState
public import OAI.NumberTheory.HeckeWeil.EN.SystemAPI
public import OAI.NumberTheory.HeckeWeil.EN.ProveGrade

/-!
# Assemble SysAPI
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale}

variable {ι : Type} {ν : ι → ℝ} (S : Sys s ν)

lemma sysResults : S.Results where
  arithmetic A := arithmetic S A
  val_emHN V := val_emHN S V

/-- SysAPI, including GradeAPI. -/
theorem sysAPI : SysAPI where
  toGradeAPI := gradeAPI
  inst := sysResults

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
