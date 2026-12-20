/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.EmLaws
public import OAI.NumberTheory.HeckeWeil.EN.BuildEm
public import OAI.NumberTheory.HeckeWeil.EN.GradeAPI

/-!
# Discharge of GradeAPI
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

variable {s : Scale}

lemma lattice (G : Geo s) : LatticeResults G where
  val_box := ENProof.val_box
  box_le_box := ENProof.box_le_box

/-- Emitter operations. Includes `EmAPI`. -/
theorem gradeAPI : GradeAPI where
  toEmAPI := emAPI
  lattice_inst := lattice

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
