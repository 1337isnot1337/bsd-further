/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.FeeAPI
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

/-- Arithmetic prices with extended coefficients. -/
class TargetAPI : Prop where
  bigArithmeticPrices : BigArithmeticPrices

/-- Translation invariance follows pointwise from the nonarchimedean score rule. -/
theorem StripAPI.of_scores [Price.ScoreRules] : StripAPI := by
  refine ⟨?_⟩
  intro K _ C L hc
  let _ : C.Full := ⟨fun h => (hc h).elim⟩
  refine ⟨?_⟩
  intro X _ V s hv hs T e
  simp only [Law.score, Price.scoreReal, Price.score_transl _ hc hv hs]

/-- The arithmetic prices, width, score and volume estimates used in the rank proof. -/
class API : Prop extends TargetAPI, WidthAPI, ScoreAPI, GetsAPI, VolAPI, StripAPI

end OAI.NumberTheory.HeckeWeil.T
