/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.API
import OAI.NumberTheory.HeckeWeil.T.Arithmetic
import OAI.NumberTheory.HeckeWeil.T.Strip
import OAI.NumberTheory.HeckeWeil.T.Volume

namespace OAI.NumberTheory.HeckeWeil.T

/-- Prices for the table construction and estimates for the separation argument. -/
public theorem api : API where
  toTargetAPI := ⟨arithmetic, extended⟩
  toWidthAPI := inferInstance
  toScoreAPI := inferInstance
  toGetsAPI := inferInstance
  toVolAPI := inferInstance
  toStripAPI := inferInstance

end OAI.NumberTheory.HeckeWeil.T
