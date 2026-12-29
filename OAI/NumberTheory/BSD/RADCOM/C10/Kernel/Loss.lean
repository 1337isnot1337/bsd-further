/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Chain
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Single
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.JointCuts
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.BoardProducts
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

namespace Kernel

open scoped Classical

variable {I K L : Type} [Fintype I] [Fintype K] [Fintype L]
variable (s : Kit) [s.AtomLaw] {d : Desk} (f : I ↪ d.I)
variable (B : Solo I K) (R : Pins I) (t : R.J ↪ Shade)

lemma pin_typed (hs : Sep (pinTint d.paint) t) (r : R.J → ℝ) :
    d.sectionCut s f (B.mixed R t) ≤ (pinArr s d B R t r).src.full := by
  rw [src_pinArr, mul_assoc]
  apply (Desk.sectionCut_le s f (B := B.mixed R t) hs).trans
  exact Cut.mul_le_full (d.core_le s) le_rfl

lemma tray_cyl :
    d.sectionCut s f B.atom ≤ d.core s * (s.tray B.atom).full := by
  rw [← B.panel]
  exact Desk.sectionCut_le s f (B.clean.sep d)

lemma tray_typed (r : K → ℝ) :
    d.sectionCut s f B.atom ≤ (trayArr s d B r).src.full := by
  rw [src_trayArr]
  exact (tray_cyl s f B).trans (Cut.mul_le_full (d.core_le s) le_rfl)

variable [s.OfSky] [s.Calib]

/-- Pin loss bound from peeling a retained sub-atom. -/
lemma pin_loss_le [DecidableEq R.J] (hd : d.P.base.PosDef) (hs : Sep (pinTint d.paint) t)
    {S : Finset R.J} {j : R.J} {e : L ↪ R.J} {l : L} (h : Keep S j e l)
    (r : R.J → ℝ) (hr : r j ∈ Set.Ioc (0 : ℝ) 1)
    {m c : ℝ} {b : QCol K} {C : HMat K}
    (peel : Sweep.Peel
      (HMat.block ((R.selectPins e).res (d.seen f)) (B.cross (R.selectPins e) (d.seen f))
        (B.res s.a (d.seen f))) l m c b C) :
    let U := d.sectionCut s f (B.mixed R t)
    len ((pinArr s d B R t (stage 1 r S)).map U) -
      len ((pinArr s d B R t (stage 1 r (insert j S))).map U) ≤
      len (d.core s) * m ^ s.a * Sweep.bill s.bareVol s.a (r j) c b C := by
  intro U
  let R' := R.selectPins e
  let t' := e.trans t
  let r' := stage 1 r (insert j S) ∘ e
  have hs' : Sep (pinTint d.paint) t' := fun _ _ => hs _ _
  have off : pinOff s R t e (stage 1 r (insert j S)) = pinOff s R t e (stage 1 r S) := by
    refine Finset.ten_congr' fun i hi => ?_
    rw [h.off 1 r i (mem_offRange.mp hi)]
  rw [pin_split s d B R t e, pin_split s d B R t e, off, h.old,
    show (1 : R.J → ℝ) ∘ e = 1 from rfl, pinArr_one, ← src_pinArr s d B R' t' r']
  refine (loss_cylinder s _ _ (pin_typed s f B R' t' hs' r') ?_).trans ?_
  · rw [pinOff_src s B]
    exact d.sectionCut_emb s f (b := B.mixedEmb R t e) ⟨fun _ => rfl, fun _ => rfl⟩ hs
  apply (mul_le_of_le_one_right (Cut.len_nonneg _) (pinOff_tgt ..)).trans
  have ho (i : L) (hne : i ≠ l) : r' i = 1 := by simpa [r', hne] using h.new 1 r i
  rw [pinArr_single s d f B R' t' hs' r' l ho, show r' l = r j by simpa [r'] using h.new 1 r l]
  exact s.len_ker_combine_exitSpr_le hd f (B.mixed R' t') rfl hr
    (by rw [B.mixed_res]; exact peel)

/-- Tray loss bound by shortening retained residual, with omitted-slot factors. -/
lemma tray_loss_le [DecidableEq K] (hd : d.P.base.PosDef)
    {S : Finset K} {j : K} {e : L ↪ K} {l : L} (h : Keep S j e l)
    (r : K → ℝ) (hr : 0 ≤ r j) (hw : r j ≤ (B.ind j).h) :
    let U := d.sectionCut s f B.atom
    let r₀ k := (B.ind k).h
    len ((trayArr s d B (stage r₀ r S)).map U) -
      len ((trayArr s d B (stage r₀ r (insert j S))).map U) ≤
      len (d.core s) * s.bareVol ((B.res s.a (d.seen f)).select e -
          (r j / s.a) • HMat.diagId {l}) *
        ∏ k ∈ offRange e, max (stage r₀ r S k) 0 := by
  intro U r₀
  let B' := B.restrict e
  let r' := stage r₀ r (insert j S) ∘ e
  have off : trayOff s B e (stage r₀ r (insert j S)) = trayOff s B e (stage r₀ r S) := by
    refine Finset.ten_congr' fun i hi => ?_
    rw [h.off r₀ r i (mem_offRange.mp hi)]
  rw [tray_split s d B e, tray_split s d B e, off, h.old,
    show r₀ ∘ e = (fun k => (B'.ind k).h) from rfl, trayArr_self, ← src_trayArr s d B' r']
  refine (loss_cylinder s _ _ (tray_typed s f B' r') ?_).trans ?_
  · rw [trayOff_src]
    exact d.sectionCut_emb s f (b := B.restrictEmb e) ⟨fun _ => rfl, fun _ => rfl⟩ (B.clean.sep d)
  apply (mul_le_mul_of_nonneg_left (trayOff_tgt ..) (Cut.len_nonneg _)).trans
  have ho (i : L) (hne : i ≠ l) : r' i = r₀ (e i) := by simpa [r', hne] using h.new r₀ r i
  have hw' : r j ≤ (B'.ind l).h := show r j ≤ (B.ind (e l)).h by rwa [h.here]
  unfold Desk.sectionCut
  rw [trayArr_single s d f B' r' l ho, show r' l = r j by simpa [r'] using h.new r₀ r l,
    s.len_ker_combine_exitInd_solo hd f B' l le_rfl hr hw', sub_zero, ← B.restrict_res]

end Kernel

end OAI.NumberTheory.BSD.RADCOM.C10
