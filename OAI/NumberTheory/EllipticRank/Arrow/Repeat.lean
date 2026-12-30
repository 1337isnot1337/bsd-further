/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Arrow.Legato
public import OAI.NumberTheory.EllipticRank.HX.Matrix
public import OAI.NumberTheory.RankCircuits.HX.DescPi
public import OAI.NumberTheory.RankCircuits.HX.DimPi

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {X Y : C.Obj}
variable (I : NSA.Obj.{0}) [G.Small I]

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

end OAI.NumberTheory.RankCircuits.HX.Hom
