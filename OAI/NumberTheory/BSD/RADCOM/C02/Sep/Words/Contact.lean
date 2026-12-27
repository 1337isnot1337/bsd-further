module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Decay
public import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Active

/-! The contact of the word box with its repeated register.
One box works simultaneously for the whole finite menu. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall QBox Real Filter

variable {A : Slots} {I : Type} [Fintype I]

private abbrev U := Slots.of Unit

private def panel (x : QBox A A) (hx : x.Good) : Panel A where
  i := U.prod (A.prod A)
  P := (x.repeatOn A).repeatOn U
  good := (hx.repeatOn _).repeatOn _
  S := (Equiv.refl U).prodCongr (.prodComm A A)
  invol _ := rfl

private lemma gain (v : QBox A A) (hx : ((outer A).concat v).Good) (f : Fare)
    (he : f.h * √(log (Fintype.card A)) = 0.5) (hh : f.h ≤ 0.00001)
    (hv : mass f.h v ≤ 1e-13) : (panel _ hx).Gain f := by
  let w := (v.repeatOn A).repeatOn U
  let y := ((band A A).repeatOn U).concat w
  have hw (q : ℝ) : f.w (Fare.trail ((band A A).repeatOn U) w q) =
      f.w (Fare.trail (outer A) v q) := by
    have e : (((Fare.trail (outer A) v q).repeatOn A).repeatOn U).Iso
        (Fare.trail ((band A A).repeatOn U) w q) (.refl _) (.refl _) :=
      (((iso_repeat_concat (outer A) (v.shift (-q))).repeatOn (.refl U)).trans
        (iso_repeat_concat _ _))
    rw [← f.w_iso e, Fare.trail, f.w_repeat (((full_outer A).concat _).repeatOn A),
      f.w_repeat ((full_outer A).concat _)]
  have hd : Fare.Decay fun q => f.w (Fare.trail ((band A A).repeatOn U) w (4 * f.h * q)) :=
    fun q hq => by dsimp only; rw [hw]; exact decay f v hv (by linarith) q hq
  have b := f.power_pay (E := A) (R := U) w he hh hd
  let p := panel _ hx
  have e : p.P.Iso y (.refl _) (.refl _) :=
    ((iso_repeat_concat (outer A) v).repeatOn (.refl U)).trans (iso_repeat_concat _ _)
  have e' : p.Q.Iso (y.perm p.S) (.refl _) (.refl _) := e.perm _ _ fun _ => rfl
  filter_upwards [b] with m hm J eq
  change _ + _ ≤ f.w ((p.P.power J).concat (p.Q.power J))
  rw [f.w_iso ((e.power (.refl J)).concat (e'.power (.refl J))), f.w_iso e]
  exact hm J eq

theorem contact (g : I → A.GLQ) (hi : Fintype.card I ≤ 32) {h : ℝ} (hh : 0 < h)
    (he : h * √(log (Fintype.card A)) = 0.5) (hs : h ≤ 0.00001) :
    ∃ p : Panel A, ∀ f : Fare, f.h = h → p.Gain f ∧
      ∀ {H : Hall} {s : Scene H A}, s.Renders p →
      ∃ x : H.Pt A, Capped x ∧ 0.2 ≤ dist (H.rep A x) (H.cross A x) ∧
        ∀ i, shift x (-(100 * h)) ≤ H.mix (g i) x ∧ H.mix (g i) x ≤ shift x (100 * h) := by
  let k : Bool × I → A.GLQ := fun t => if t.1 then g t.2 else (g t.2).symm
  obtain ⟨v, m, ⟨a, r⟩, b⟩ := build k hh (by simp; omega)
  let y := (outer A).concat v
  refine ⟨panel _ r.good, fun f hf => ⟨gain v _ f (hf.symm ▸ he) (hf.symm ▸ hs) (hf.symm ▸ m), ?_⟩⟩
  intro H s t
  let x := s.pt A y
  have e : s.pt (panel _ r.good).i (panel _ r.good).P = H.rep U (H.rep A x) := by
    exact (t.stack U _ (fun _ => r.good.repeatOn A)).trans
      (congrArg (H.rep U) (t.stack A _ (fun _ => r.good)))
  refine ⟨x, t.valued.capped A r, ?_, fun i => ?_⟩
  · have l := t.apart
    rw [Panel.Q, t.perm _ _ _ (panel _ r.good).good, e] at l
    have w : H.perm (panel _ r.good).S (H.rep U (H.rep A x)) = H.rep U (H.cross A x) := by
      exact ((((H.faces x).rep A).rep U).perm _).ext
        ((((H.faces x).rep A).perm _).rep U) fun _ _ => Iff.rfl
    change 0.2 ≤ dist _ (H.perm _ _) at l
    exact l.trans_eq ((congrArg (dist (H.rep U (H.rep A x))) w).trans
      ((H.repRow U).dist_eq _ _))
  · have aux (j) : shift (H.mix (k j) x) (-(100 * h)) ≤ x := by
      have u := t.mono ((r.good.mix (k j)).shift _) r.good (b j)
      rwa [t.shift _ _ (r.good.mix _), t.mix _ _ r.good] at u
    constructor
    · have u := (H.mixRow (g i)).mono (aux (false, i))
      rw [(H.mixRow _).shift_eq] at u
      change shift (H.mix (g i).symm.symm (H.mix (g i).symm x)) _ ≤ _ at u
      rwa [H.mix_symm (g i).symm] at u
    · have u := shift_mono (100 * h) (aux (true, i))
      dsimp only at u
      rw [AR.shift_shift, neg_add_cancel, AR.shift_zero] at u
      exact u

end OAI.NumberTheory.BSD.RADCOM.WordPanel
