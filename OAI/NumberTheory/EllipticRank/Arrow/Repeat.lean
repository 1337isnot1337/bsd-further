/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Arrow.Legato
public import OAI.NumberTheory.EllipticRank.HX.Matrix
public import OAI.NumberTheory.RankCircuits.HX.DescPi
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.EllipticRank.Arrow.Subaction

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X Y : C.Obj}
variable (I : NSA.Obj.{0}) [G.Small I]

theorem Links.many_maps {a : X ⟶ₕ X} {b : Y ⟶ₕ Y} {f : X ⟶ₕ Y}
    (h : f.Links a b) : (f.pow I).Links (a.pow I) (b.pow I) := by
  unfold Links
  rw [pow_comp, pow_comp, h]

theorem Links.many_pi {f : I → X ⟶ₕ Y} {a : X ⟶ₕ X} {b : Y ⟶ₕ Y}
    (h : ∀ i, (f i).Links a b) (hf : Legal f := by legal) :
    (Hom.pi f).Links a (b.pow I) := by
  unfold Links
  ext x i
  simp (disch := licit) [(h i).app]

theorem kernel_many (a : X ⟶ₕ Y) :
    (a.pow I).ker.dim = G.res (hcard I) * a.ker.dim := by
  rw [pow_ker, Obj.Sub.pow, Obj.Sub.dim_pi (fun _ => a.ker), Scale.sum_const]

instance [X.Lucid] : Lucid (no_index (Πₕ _ : I, X)) := ⟨by
  rw [pi_den,Lucid.den]; simp⟩

instance [X.Whole] : Whole (no_index (Πₕ _ : I, X)) where
  le U := by
    rw [pi_num (by legal)]
    apply Zone.le_iff.mpr
    intro x hx
    rw [Zone.mem_pi]
    intro i
    exact Whole.le X _ (Zone.act_mem_image (Knobs.eval _ i) hx)

variable [X.Whole] [Y.Whole]

theorem byMap_many (f : kx.Arr X.wire Y.wire) :
    (Πₕ _ : I, X).byMap (Πₕ _ : I, Y) (Knobs.block fun _ => f) =
      (X.byMap Y f).pow I :=
  Descends.hom_block (fun _ => X.descends Y f)

theorem weight_many (a : X ⟶ₕ Y) {w : ∀ {A}, C.Zone A → G.R} (hw : IsWeight (@w))
    (h : w a.graph.zone = 0) :
    w (a.pow I).graph.zone = 0 := by
  let p := (Knobs.block fun _ : I => Knobs.fst X.wire Y.wire).pair
      (Knobs.block fun _ : I => Knobs.snd X.wire Y.wire)
  let u := (Hom.fst X Y).pow I
  let v := (Hom.snd X Y).pow I
  have wire : (Πₕ _ : I, X ×ₕ Y).byMap _ p = u.pair v := by
    unfold p
    rw [byMap_pair,byMap_many,byMap_many]
    rfl

  -- Group the inputs and outputs of the repeated graph map separately.
  have regroup : (u.pair v).comp (((id X).pair a).pow I) =
      (id _).pair (a.pow I) := by
    apply Hom.ext
    intro x
    apply El.ext
    · ext i
      simp [u]
    · ext i
      simp [v]
  have e : (a.pow I).graph = (u.pair v).image (a.graph.pow I) := by
    rw [graph_eq_range, graph_eq_range a, ← pow_range]
    rw [range, range, ← image_comp, regroup]
  rw [e,← wire,zone_byMap_image]
  refine le_antisymm ((hw.image_le _ _).trans ?_) (hw.nonneg _)
  rw [Obj.Sub.pow, Obj.Sub.zone_pi (U := fun _ : I => a.graph), hw.pi (fun _ : I => a.graph.zone)]
  simp [h]

end OAI.NumberTheory.RankCircuits.HX.Hom

namespace OAI.NumberTheory.EllipticRank.Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X : C.Obj}
variable {e : ★(Env)} {S : ★(Stock e.d)} (a : Action e S X)
variable (I : NSA.Obj.{0}) [G.Small I]

/-- Repeat a housing action by taking the block diagonal power of each operator. -/
def many : Action e S (Πₕ _ : I, X) where
  scalar s := (a.scalar s).pow I
  gate t := (a.gate t).pow I
  legal_scalar := by legal
  legal_gate := by legal
  identity := by rw [a.identity, Hom.pow_id]
  mul f g := by rw [Hom.pow_comp, a.mul f g]
  add_scalar f g h := by rw [a.add_scalar f g h, Hom.pow_add]
  add_gate f g h := by rw [a.add_gate f g h, Hom.pow_add]
  post f g := by rw [Hom.pow_comp, a.post f g]
  pre f g := by rw [Hom.pow_comp, a.pre f g]
  missing f g := by rw [a.missing f g, Hom.pow_zero]
  square f g h i j := by rw [Hom.pow_comp, Hom.pow_comp, a.square f g h i j]

theorem atKey_many (k) : (a.many I).atKey k = (a.atKey k).pow I := by
  cases k <;> rfl

end OAI.NumberTheory.EllipticRank.Housing.Action
