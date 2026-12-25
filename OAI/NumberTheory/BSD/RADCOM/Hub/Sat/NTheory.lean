/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor

/-! # Saturation on the neutral category -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh

class NSatTheory : Prop where
  sat (W : Coh) [W.Core] [W.Monster] : W.N.Sat

end OAI.NumberTheory.BSD.RADCOM.Coh
