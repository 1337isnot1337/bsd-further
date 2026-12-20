/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.EN.EmLaws

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

/-- Difference input. -/
def diff (x : G A) (f : Value A B) (y : G B) : G (B ×ₑ A) :=
  (Gate.difference f).act (x ⊗ₑ y)

/-- Incoming test by carry. The added value on the old second
factor depends also on the current first label. -/
lemma incoming_diff (x : G A) (f : Value A B) (y : G B) (z : G C) (g : Value C A) (h : Value C B) :
    disp z (h.pair g) (diff x f y) ≤ disp z g x +
      disp (z ⊗ₑ x) (fun i p => h i p.1 + f i (p.2 + g i p.1) - f i p.2) y := by
  let k : Value (C ×ₑ A) B := fun i p => h i p.1 + f i (p.2 + g i p.1) - f i p.2
  have d := Trip.assoc ≫ₑ (Trip.act (Gate.difference f) (x ⊗ₑ y)).right z
  apply (d.symm ≫ₑ Trip.shear _ k _ ≫ₑ (Trip.shear z g x).left _ ≫ₑ d).finish
  · dsimp [k]; exact le_of_eq (by ring)
  · apply Gate.ext
    intro i p
    ext <;> simp [k, -Equiv.addRight_add]; abel

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
