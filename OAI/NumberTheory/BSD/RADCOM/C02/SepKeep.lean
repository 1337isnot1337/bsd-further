/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCat
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral

/-!
# Separating test in limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Filter Sheet

class Keep : Prop where
  strong
    {W T : Coh} [W.Core] [T.Core] [W.C.Linear ℚ] [T.C.Linear ℚ] (F : Coh.Strong W T) {d : ℕ → ℕ}
    : CatSep d W.N → CatSep d T.N

end OAI.NumberTheory.BSD.RADCOM.Sep
