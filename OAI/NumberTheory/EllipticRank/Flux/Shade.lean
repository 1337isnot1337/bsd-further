/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Flux.Clean
public import OAI.NumberTheory.EllipticRank.Flux.Paint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
set_option backward.isDefEq.respectTransparency false
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

variable {m : Mill z} {r : Pool z} {X Y : m.C.Obj}
variable {I : NSA.Obj.{0}} [z.G.Small I] {A : I → m.C.Obj}

/-- PP recipe for a cut. -/
abbrev Shade (r : Pool z) (U : X.Sub) :=
  {d : r.Paint X.wire // d.read m = U.zone}

/-- Pair of PP recipes documenting plainness. -/
abbrev Canvas (r : Pool z) (X : m.C.Obj) :=
  Shade r (⊤ : X.Sub) × Shade r (⊥ : X.Sub)

theorem Plain.canvas (h : Plain r X) : Nonempty (Canvas r X) := by
  rcases h with ⟨⟨d,hd⟩,⟨e,he⟩⟩
  exact ⟨⟨⟨d,hd⟩,⟨e,he⟩⟩⟩

namespace Shade
open Pool

variable {U : X.Sub} {V : Y.Sub}

@[legal_def 3] def move {T : X.Sub} (d : Shade r U) (e : U = T) : Shade r T :=
  ⟨d.1, by subst T; exact d.2⟩

@[legal_def 3] def prod (d : Shade r U) (e : Shade r V) : Shade r (U.prod V) :=
  ⟨d.1.prod e.1, by rw [Paint.read_prod,d.2,e.2]; rfl⟩

@[legal_def 3] def pi {T : ∀ i, (A i).Sub} (d : ∀ i, Shade r (T i))
    (hA : Legal A := by legal) (hT : Legal T := by legal) (hd : Legal d := by legal) :
    Shade r (HX.Obj.Sub.pi T) :=
  ⟨Paint.pi (fun i => (d i).val), by
    rw [Paint.read_pi,HX.Obj.Sub.zone_pi]
    simp only [show ∀ i, _ from fun i => (d i).prop]⟩

def pow (d : Shade r U) (I : NSA.Obj.{0}) [z.G.Small I] : Shade r (U.pow I) :=
  Shade.pi (fun _ => d)

/-- Carry PP recipe along a spelled map, with raw material
  (denominator for image, numerator for preimage). -/
@[legal_def 3] def image {f : X ⟶ₕ Y} (d : Shade r U) (p : Spell f) (cy : Shade r (⊥ : Y.Sub)) :
    Shade r (f.image U) :=
  ⟨(d.val.map p.val).join cy.val,by
    rw [Paint.read_join,Paint.read_map,d.2,cy.2]
    exact (by simpa only [p.hom] using! (p.desc.zone_image U).symm)⟩

/-- Carry PP recipe along a spelled map, with raw material
  (denominator for image, numerator for preimage). -/
@[legal_def 3] def preimage {f : X ⟶ₕ Y} (d : Shade r V) (p : Spell f) (cx : Shade r (⊤ : X.Sub)) :
    Shade r (f.preimage V) :=
  ⟨cx.val.requireIn p.val d.val,by
    rw [Paint.read_requireIn,d.2,cx.2]
    exact (by simpa only [p.hom] using! (p.desc.zone_preimage V).symm)⟩

end Shade

namespace Canvas

@[legal_def 3] def prod (c : Canvas r X) (d : Canvas r Y) : Canvas r (X ×ₕ Y) :=
  (c.1.prod d.1,c.2.prod d.2)

@[legal_def 3]
def pi (c : ∀ i, Canvas r (A i)) (hA : Legal A := by legal) (hc : Legal c := by legal) :
    Canvas r (Πₕ i, A i) :=
  ((Shade.pi (fun i => (c i).1)).move (HX.Obj.Sub.pi_top hA),
    (Shade.pi (fun i => (c i).2)).move HX.Obj.Sub.pi_bot)

@[legal_def 3] def pow (c : Canvas r X) (I : NSA.Obj.{0}) [z.G.Small I] :
    Canvas r (X.pow I) :=
  pi (fun _ => c)

@[legal_def 3]
def graph {f : X ⟶ₕ Y} (c : Canvas r X) (d : Canvas r Y) (p : Spell f) : Shade r f.graph :=
  (c.1.image ((Spell.id X).pair p) (c.prod d).2).move (by
    ext x; simp [hx_mem,HX.Obj.El.ext_iff])

/-- Raw materials for the source from a graph and denominator. -/
@[legal_def 3] def source {f : X ⟶ₕ Y} (g : Shade r f.graph) (d : Shade r (⊥ : X.Sub)) :
    Canvas r X :=
  ⟨(g.image (.fst ..) d).move (by ext; simp [hx_mem,HX.Obj.El.exists_pair]),d⟩
