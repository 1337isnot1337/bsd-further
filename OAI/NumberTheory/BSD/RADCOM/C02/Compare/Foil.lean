/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Fan.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs

/-! # Spectral frame of a Deck (Fan Base) -/

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD.RADCOM.TPM

abbrev Deck.frm (D : Deck Fan.E) : Spectrum.Frame D.S where
  E := Fan.E
  apt := D.a

end OAI.NumberTheory.BSD.RADCOM.TPM
