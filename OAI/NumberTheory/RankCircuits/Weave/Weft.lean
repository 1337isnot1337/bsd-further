/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.Rate
public import OAI.NumberTheory.RankCircuits.Rectangle.Port

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth


namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
open RateGrid

/-- Projector for a coordinate of the horizontal mesh. -/
@[legal_def 1] def weftCut (s : Slot) (i : Index z.G) : z.X s ⟶ₕ z.X s :=
  z.rad s (s.fcut (l i))

/-- Coordinate object for the horizontal mesh. -/
@[legal_def 1] abbrev weftAt (s : Slot) (i : Index z.G) : z.C.Obj :=
  (z.weftCut s i).ker.quo

/-- Horizontal mesh HX object. -/
@[legal_def 1] def weft (s : Slot) : z.C.Obj :=
  Πₕ i : Index z.G, z.weftAt s i

/-- Projection onto a mesh coordinate. -/
@[legal_def 1] abbrev weftProj (s : Slot) (i : Index z.G) : z.X s ⟶ₕ z.weftAt s i :=
  (z.weftCut s i).ker.proj

/-- Subobject map projecting simultaneously to the horizontal mesh.
Coordinates form a product even on a single input subspace. -/
@[legal_def 1] def weaver (s : Slot) : CutMap (z.X s) (z.weft s) where
  toFun U := HX.Obj.Sub.pi (fun i => (z.weftProj s i).image U)
  mono _ _ le := HX.Obj.Sub.pi_mono (fun _ => Hom.image_mono _ le)
  bot := by simp
  top := by
    have eq (i) : (z.weftProj s i).image ⊤ = ⊤ := (HX.Obj.Sub.proj_surjective _).range
    simp only [eq]
    exact HX.Obj.Sub.pi_top
  legal := by legal

/-- Image flag on the horizontal mesh. -/
@[legal_def 1] def weave (s : Slot) : (z.X s).Flag → (z.weft s).Flag :=
  (z.weaver s).map

variable {s : Slot}

theorem weaver_eq (U : (z.X s).Sub) :
    z.weaver s U = HX.Obj.Sub.pi (fun i => (z.weftProj s i).image U) := rfl

theorem weaver_sup (U V : (z.X s).Sub) :
    z.weaver s (U ⊔ V) = z.weaver s U ⊔ z.weaver s V := by
  simp only [weaver_eq,Hom.image_sup]
  exact HX.Obj.Sub.pi_sup

theorem cut_weave (X : (z.X s).Flag) (t : ℝˢ) :
    (z.weave s X).cut t = z.weaver s (X.cut t) := rfl

theorem weave_sup (X Y : (z.X s).Flag) :
    z.weave s (X ⊔ Y) = z.weave s X ⊔ z.weave s Y := by
  ext1; exact z.weaver_sup _ _

end Station
end OAI.NumberTheory.RankCircuits.Square
