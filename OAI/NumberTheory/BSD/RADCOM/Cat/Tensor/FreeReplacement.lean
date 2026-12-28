/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Shape
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.IsoFib

/-!
# Aliases of a functor

Given a (weak) functor F from C to D, an aliasing is a pair of strict functors
from A to C and D, related by a comparison iso via F. It lifts comparison squares
with a free source, on the nose. See `FreeProvider` for existence.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

namespace Map

variable {C D A : Sheet}
variable [C.Ab] [C.Tensor] [C.Tag]
variable [D.Ab] [D.Tensor] [D.Tag]
variable [A.Ab] [A.Tensor] [A.Tag]
variable {F : C.Map D} [F.Sym]
variable {P : A.Map C} [P.Sym]
variable {F' : A.Map D} [F'.Sym]

/-- Property of strict functors P and F' with comparison α above F. -/
structure IsAliasing (α : (F.comp P).Trans F') : Prop where
  isIso : α.IsIso
  monoidal : α.Monoidal

  /-- Lift a comparison square from a free sheet. -/
  lift {E : Sheet} [E.Ab] [E.Tensor] [E.Tag] [E.StrictZero] [E.FreeShape]
    {G : E.Map C} [G.Total] [G.PP] [G.Sym] [G.Strict]
    {H : E.Map D} [H.Total] [H.PP] [H.Sym] [H.Strict]
    (η : (F.comp G).Trans H) : η.IsIso → η.Monoidal →
    ∃ (J : E.Map A) (_ : J.Total) (_ : J.PP) (_ : J.Sym) (_ : J.Strict),
      P.comp J = G ∧ F'.comp J = H ∧ ∀ X, α.app (J.ob X) = η.app X

end Map

end OAI.NumberTheory.BSD.RADCOM.Sheet
