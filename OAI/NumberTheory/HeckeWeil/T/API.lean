/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.FeeAPI
public import OAI.NumberTheory.HeckeWeil.T.GetsAPI
public import OAI.NumberTheory.HeckeWeil.T.ScoreAPI
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
public import OAI.NumberTheory.HeckeWeil.T.ReductionAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

/-- Both headline theorems about prices. -/
class TargetAPI : Prop where
  arithmeticPrices : ArithmeticPrices
  bigArithmeticPrices : BigArithmeticPrices

/-- The arithmetic prices, width, score and volume estimates used in the rank proof. -/
class API : Prop extends TargetAPI, WidthAPI, ScoreAPI, GetsAPI, VolAPI, StripAPI

end OAI.NumberTheory.HeckeWeil.T
