/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.RFDefs
public import OAI.NumberTheory.BSD.RADCOM.C07.E.KDProof
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Pass
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Cross

/-!
# UI criterion service
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Coh

public theorem rfUITheory : RFUITheory where
  criterion := by
    intro ι _ U _ W _ V _ _ L lines P X R c h
    have := L.torComplete
    have := Coh.kd V P
    exact h.pass lines
  cross := by
    intro _ _ _ _ _ _ _ _ L _ _ _ a hy _ hp _ hd _ _ _ lines m hm w
    exact a.cross hy hp hd lines hm w

end OAI.NumberTheory.BSD.RADCOM
