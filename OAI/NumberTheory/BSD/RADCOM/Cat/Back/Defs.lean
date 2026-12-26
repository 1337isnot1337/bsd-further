/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

/-- Data of the strict mirror. Laws separate (for unconditional
choice of data). `perp`, `orth` should automatically clip to their
host. -/
structure Mirror (C : Sheet) where
  cat : Sheet
  ob : C.Ob ≃ cat.Ob
  arr : C.Arr ≃ cat.Arr
  perp : C.Ob → C.Cut → cat.Cut
  orth : C.Ob → cat.Cut → C.Cut

variable {C : Sheet}

/-- Core laws of the strict mirror. -/
structure Mirror.Laws (m : C.Mirror) : Prop where
  arr_on (f) : m.arr f :ₒ m.ob f.tgt ⟶ m.ob f.src
  ob_zero : m.ob 0 = 0
  ob_plus (X Y) : m.ob (X ⊞ Y) = m.ob X ⊞ m.ob Y
  arr_id (X) : m.arr X.id = (m.ob X).id
  arr_comp {f g : C.Arr} : f.tgt = g.src → m.arr (g ⊚ f) = m.arr f ⊚ m.arr g
  arr_add {f g : C.Arr} : f.Par g → m.arr (f + g) = m.arr f + m.arr g
  arr_fst (X Y) : m.arr (X.fst Y) = (m.ob X).inl (m.ob Y)
  arr_snd (X Y) : m.arr (X.snd Y) = (m.ob X).inr (m.ob Y)
  perp_le (X U) : m.perp X U ≤ (m.ob X).full
  orth_le (X V) : m.orth X V ≤ X.full
  perp_orth (X V) : m.perp X (m.orth X V) = V ⊓ (m.ob X).full
  orth_perp (X U) : m.orth X (m.perp X U) = U ⊓ X.full
  perp_anti (X) : Antitone (m.perp X)
  orth_anti (X) : Antitone (m.orth X)
  perp_comap (f : C.Arr) {U} : U ≤ f.tgt.full →
    m.perp f.src (f.comap U) = (m.arr f).map (m.perp f.tgt U)

/-- Package including instances. -/
structure BackKit (C : Sheet) extends C.Mirror where
  ab [C.Ab] : cat.Ab
  tens [C.Tensor] : cat.Tensor
  rect [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] :
    letI := tens; cat.Rectangle
  bi [C.Tensor] [C.Biexact] : let := tens; cat.Biexact
  charge : C.Charge → cat.Charge
  length [C.Length] : cat.Length
  ranked [C.Length] [C.Ranked] : let := length; cat.Ranked
  complete [C.Length] [C.Complete] : let := length; cat.Complete
  prod [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.Length] [C.ProductLength] :
    let := tens; let := rect; let := length; cat.ProductLength

namespace BackKit

attribute [local instance] ab tens rect length

/-- Compatibility laws. -/
structure Laws (k : C.BackKit) : Prop extends k.toMirror.Laws where
  arr_incl [C.Ab] (X U) : k.arr (X.incl U) = (k.ob X).proj (k.perp X U)
  arr_proj [C.Ab] (X U) : k.arr (X.proj U) = (k.ob X).incl (k.perp X U)
  ob_one [C.Tensor] : k.ob 1 = 1
  ob_mul [C.Tensor] (X Y) : k.ob (X*Y) = k.ob X * k.ob Y
  arr_mul [C.Tensor] (f g) : k.arr (f*g) = k.arr f * k.arr g
  arr_swap [C.Tensor] (X Y) : k.arr (X.swap Y) = (k.ob Y).swap (k.ob X)
  charge_perp (q : C.Charge) {X U} : U ≤ X.full →
    k.charge q (k.perp X U) = q.obj X - q U
  len_perp [C.Length] {X U} : U ≤ X.full → len (k.perp X U) = X.rk - len U

end BackKit
end OAI.NumberTheory.BSD.RADCOM.Sheet
