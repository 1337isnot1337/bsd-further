/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Map

/-!
# Linearity and tensors on ultraproduct links
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Length]
variable {A B : ∀ i, (C i).Cut} [Small.{1} ι]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m : F.UPLink} {u v : D.Cut} [∀ i, (C i).Reg]

variable {K : Type*} [Field K] [∀ i, (C i).Linear K] [D.Linear K] [F.Linear K] in
theorem Arr.sca (l : F.UPLink) (c : K) : l.Arr l (fun i => (l.src i).sca c) (l.tgt.sca c) := by
  refine arr_of _ _ (.of_forall fun _ => by wt) ?_
  rw [UP.arr_sca l.fits]
  exact Link.arr_sca ..

variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength] [D.Tensor]

variable [F.Sym] [D.Rectangle] [F.PP] in
theorem Cut.mul [F.Rect] (h : l.Cut A u) (k : m.Cut B v) :
    (l * m).Cut (fun i => A i * B i) (u * v) := by
  refine cut_of _ ((h.host.and k.host).mono fun _ t => Sheet.Cut.mul_le_full t.1 t.2) ?_
  rw [UP.cut_mul h.fits k.fits, toLink_mul, Link.cut_mul _ _ h.up_le k.up_le,
    h.transport, k.transport]

variable [∀ i, (C i).Tag] [D.Tag]

def tag (l : F.UPLink) (r : ℝ) : F.UPLink where
  src i := (l.src i).tag r
  tgt := l.tgt.tag r
  fits := l.fits.tag r
  dom := by rw [UP.ob_tag l.fits]; exact F.dom_tag l.dom _
  iso := (l.toLink.tag r).iso
  iso_on := by
    simpa only [Link.src_tag, Link.tgt_tag, src_toLink, tgt_toLink, UP.ob_tag l.fits]
      using (l.toLink.tag r).iso_on
  isIso := Link.isIso _

@[simp, wt] theorem src_tag (l : F.UPLink) (r : ℝ) :
    (l.tag r).src = fun i => (l.src i).tag r := rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
