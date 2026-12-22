/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.MiddleLaw
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.LiftProbe
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.LiftInternal

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

/-- Centered volume projection laws from the basic centered laws. -/
public theorem middleLaw {G : QGroup} {a : ℕ} (S : Sky G a) [S.BaseLaw] : S.MiddleLaw where
  center_proj := Lift.center_proj S
  loss_aug := Lift.loss_aug S
  center_three := Lift.center_three S
  center_internal := Lift.center_internal S

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
