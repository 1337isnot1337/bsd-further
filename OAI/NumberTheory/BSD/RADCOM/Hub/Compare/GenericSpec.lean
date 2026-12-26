/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Defs

/-!
# Generic part of ComparisonTheory

A generic comparison supplies a strict functor and a linking isomorphism at each expression.
The lifting theorem uses these isomorphisms to construct a morphism of coherent categories.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {W V : Coh} {A : W.Anchors I} {B : V.Anchors I}

structure Comparison.GenericVia (P : Comparison A B) (g : W.G.Map V.G) [g.PP] where
  iso : Expr I → V.G.Arr
  on (x) : iso x :ₒ g.ob (A.host x) ⟶ B.host x
  isIso (x) : (iso x).Iso
  one : iso 1 = 1
  plus (x y) : iso (x ⊞ y) = iso x ⊞ iso y
  mul (x y) : iso (x * y) = iso x * iso y
  cut {x U} : U ≤ A.top x → (iso x).map (g.cut U) = P.cut x U

end OAI.NumberTheory.BSD.RADCOM.Coh
