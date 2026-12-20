/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.API
import OAI.NumberTheory.HeckeWeil.T.Prices
import OAI.NumberTheory.HeckeWeil.Flats.Proof
import OAI.NumberTheory.HeckeWeil.T.Strip
import OAI.NumberTheory.HeckeWeil.T.Volume

namespace OAI.NumberTheory.HeckeWeil.T

/-- Prices for the table construction and estimates for the separation argument. -/
public theorem api : API where
  toTargetAPI := by
    letI := Flats.api
    infer_instance
  toWidthAPI := inferInstance
  toScoreAPI := inferInstance
  toGetsAPI := inferInstance
  toVolAPI := inferInstance
  toStripAPI := inferInstance

end OAI.NumberTheory.HeckeWeil.T
