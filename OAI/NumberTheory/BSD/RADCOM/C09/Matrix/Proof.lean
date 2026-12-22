/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.MatrixLaw
import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Iteration
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Finish

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

/-- Late volume laws (and earlier laws) from raw laws. -/
public theorem matrixLaw {G : QGroup} {a : ℕ} (S : Sky G a) [S.Laws] : S.MatrixLaw :=
  have := S.centerLaw
  {
    center_repeat := S.center_repeat_eq
    center_expand := S.locally_expand
    spreadVol_reindex := S.spreadVol_equiv
    spreadVol_elim _ _ _ _ := by
      rw [S.spreadVol_assoc, HMat.reduce, HMat.ul_block, HMat.ur_block, HMat.lr_block]
    spreadVol_no_spread := S.spreadVol_empty
    spreadVol_all_spread := S.spreadVol_full
  }

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
