/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Reflected
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.ConeFold
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Fusion

Computing a batch win by the joint trial data agrees with the
singleton engine kernel tensored through.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit.Active

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI]
  [Coh.HJetAPI] [LoomTheory]
variable {a : Ask}

private theorem fire_union {S} (hs : k.Active L S) (hd : Compatible D)
    (h : k.Active L (S ∪ D)) (sep : Separate S D) (ha : a.t ∈ S) (i s) :
    k.fire L (S ∪ D) a i s = k.fire L S a i s * (k.engine.gext D).full := by
  by_cases hl : a.t.w.Legal L.B a.e a.l
  · rw [k.fire_live _ _ ⟨Finset.mem_union_left _ ha,hl⟩, k.fire_live _ _ ⟨ha,hl⟩,
      hs.cone_union hd h sep ha,
      hs.plus_union hd h sep (Draw.yProbe_mem ha i s),
      hs.plus_union hd h sep (Draw.zProbe_mem ha i),
      Cut.sup_mul_cut, Cut.sup_mul_cut]
  · rw [k.fire_dead _ _ (fun l => hl l.legal), k.fire_dead _ _ (fun l => hl l.legal)]
    change (W.η.ob (L.slot * k.ext _)).full = _
    rw [k.ext_union hs.compat hd sep, ← mul_assoc, W.η.ob_mulT, Ob.full_mul]
    rfl

theorem hit (h : k.Active L D) (ha : a.t ∈ D) (i s) :
    k.engine.hit L D a i s = k.fire L D a i s := by
  have eq : {a.t} ∪ D.erase a.t = D := by simp [ha]
  have u := fire_union (h.one ha) (h.compat.erase a.t) (eq.symm ▸ h)
    (h.compat.sep_erase ha) (a := a) (Finset.mem_singleton_self _) i s
  rw [eq] at u
  exact u.symm

end Kit.Active
end OAI.NumberTheory.BSD.RADCOM.Trials
