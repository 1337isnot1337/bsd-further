/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Matrix
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Plane

/-!
`Form.word` has matrix made of blocks.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Energy.Form

open C11

variable {β : Beta}
variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

theorem quad_eq_quadM (g : β.Form R) (x : R → ℝ) :
    g.quad x = quadM (g ()).mat x := rfl

theorem quad_word (g : I → β.Form R) (x : I × R → ℝ) :
    (word g).quad x = ∑ i, (g i).quad (fun j => x (i,j)) := by
  rw [← β.sq_dot, word, map_sum]
  simp only [β.sq_dot, Subst.quad_pull, β.select_act]

end OAI.NumberTheory.BSD.RADCOM.Energy.Form
