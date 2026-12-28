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

private def panel (x : QBox A A) (hx : x.Good) : Panel A where
  i := A.prod A
  P := x.repeatOn A
  good := hx.repeatOn _
  S := .prodComm A A
  invol _ := rfl

private lemma gain (v : QBox A A) (hx : ((outer A).concat v).Good) (f : Fare)
    (he : f.h * √(log (Fintype.card A)) = 0.5) (hh : f.h ≤ 0.00001)
    (hv : mass f.h v ≤ 1e-13) : (panel _ hx).Gain f := by
  let w := v.repeatOn A
  let y := (band A A).concat w
  have hd : Fare.Decay fun q => f.w (Fare.trail (band A A) w (4 * f.h * q)) := by
    intro q hq
    have e : ((Fare.trail (outer A) v (4 * f.h * q)).repeatOn A).Iso
        (Fare.trail (band A A) w (4 * f.h * q)) (.refl _) (.refl _) :=
      iso_repeat_concat (outer A) (v.shift _)
    dsimp only
    rw [← f.w_iso e, Fare.trail, f.w_repeat ((full_outer A).concat _)]
    exact decay f v hv (by linarith) q hq
  have b := f.power_pay (E := A) w he hh hd
  let p := panel _ hx
  have e : p.P.Iso y (.refl _) (.refl _) := iso_repeat_concat (outer A) v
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
  refine ⟨x, t.valued.capped A r, ?_, fun i => ?_⟩
  · have l := t.apart
    have e : s.pt (panel _ r.good).i (panel _ r.good).P = H.rep A x :=
      t.stack A _ (fun _ => r.good)
    rw [Panel.Q, t.perm _ _ _ (panel _ r.good).good, e] at l
    exact l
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
