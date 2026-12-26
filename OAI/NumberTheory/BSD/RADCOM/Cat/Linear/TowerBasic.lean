/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
import Mathlib.Algebra.Algebra.Tower

/-! # Scalar towers and canonical action by ℚ -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} (K L : Type*) [Field K] [Field L]

lemma Linear.eq_of_scalar (s t : C.Linear K) (h : @Sheet.scalar C K _ s = @Sheet.scalar C K _ t) :
    s = t := by
  cases s; cases t
  congr
  exact congrArg (fun e : K →+* C.Center => ⇑e) h

instance : Subsingleton (C.Linear ℚ) :=
  ⟨fun s t => Linear.eq_of_scalar _ s t (Subsingleton.elim ..)⟩

lemma Arr.qsmul_rat [s : C.Linear ℚ] (q : ℚ) (f : C.Arr) : f.qsmul q = q • f := by
  have h : Nonempty (C.Linear ℚ) := ⟨s⟩
  rw [qsmul, dite_eq_left h, Subsingleton.elim (Classical.choice h) s]

end OAI.NumberTheory.BSD.RADCOM.Sheet
