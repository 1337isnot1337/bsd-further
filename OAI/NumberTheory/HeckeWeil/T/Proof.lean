/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.API
import OAI.NumberTheory.HeckeWeil.T.Volume

namespace OAI.NumberTheory.HeckeWeil.T

/-- Width, score and volume estimates for the separation argument. -/
public theorem api : API where
  toWidthAPI := inferInstance
  toScoreAPI := inferInstance
  toGetsAPI := inferInstance
  toVolAPI := inferInstance
  toStripAPI := StripAPI.of_scores

end OAI.NumberTheory.HeckeWeil.T
