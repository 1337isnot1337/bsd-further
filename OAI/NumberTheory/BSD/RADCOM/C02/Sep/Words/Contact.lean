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

variable {D B : Slots} {I : Type} [Fintype I]

local notation "A" => D.prod B

private abbrev letters (D B : Slots) : D.prod B ≃ (Unit → D.prod B) :=
  (Equiv.funUnique Unit _).symm

private def panel (x : QBox A A) (hx : x.Good) : Panel (Unit → A) where
  i := D.prod A
  P := (x.repeatOn D).relabel (letters D B)
  good := (hx.repeatOn _).relabel _
  S := swapOut ..
  invol _ := rfl

private lemma gain (v : QBox A A) (hx : ((outer A).concat v).Good) (f : Fare)
    (he : f.h * √(log (Fintype.card D)) = 0.5) (hh : f.h ≤ 0.00001)
    (hv : mass f.h v ≤ 1e-13) : (panel _ hx).Gain f := by
  let w := v.repeatOn D
  let y := (band D A).concat w
  have hd : Fare.Decay fun q => f.w (Fare.trail (band D A) w (4 * f.h * q)) := by
    intro q hq
    have e : ((Fare.trail (outer A) v (4 * f.h * q)).repeatOn D).Iso
        (Fare.trail (band D A) w (4 * f.h * q)) (.refl _) (.refl _) :=
      iso_repeat_concat (outer A) (v.shift _)
    dsimp only
    rw [← f.w_iso e, Fare.trail, f.w_repeat ((full_outer A).concat _)]
    exact decay f v hv (by linarith) q hq
  have b := f.power_pay (D := D) (B := B) w (swapOut ..) (fun _ _ _ => rfl) he hh hd
  let p := panel _ hx
  have e : p.P.Iso y (.refl _) (letters D B).symm :=
    (iso_relabel (((outer A).concat v).repeatOn D) (letters D B)).symm.trans
      (iso_repeat_concat (outer A) v)
  have e' : p.Q.Iso (y.perm p.S) (.refl _) (letters D B).symm := e.perm _ _ fun _ => rfl
  filter_upwards [b] with m hm J eq
  change _ + _ ≤ f.w ((p.P.power J).concat (p.Q.power J))
  rw [f.w_iso ((e.power (.refl J)).concat (e'.power (.refl J))), f.w_iso e]
  exact hm J eq

theorem contact (g : I → (A).GLQ) (hi : Fintype.card I ≤ 32) {h : ℝ} (hh : 0 < h)
    (he : h * √(log (Fintype.card D)) = 0.5) (hs : h ≤ 0.00001) :
    ∃ p : Panel (Unit → A), ∀ f : Fare, f.h = h → p.Gain f ∧
      ∀ {H : Hall} {s : Scene H (Unit → A)}, s.Renders p →
      ∃ x : H.Pt A, Capped x ∧ 0.2 ≤ dist (H.rep D x) (H.flip (H.rep D x)) ∧
        ∀ i, shift x (-(100 * h)) ≤ H.mix (g i) x ∧ H.mix (g i) x ≤ shift x (100 * h) := by
  let k : Bool × I → (A).GLQ := fun t => if t.1 then g t.2 else (g t.2).symm
  obtain ⟨v, m, ⟨a, r⟩, b⟩ := build k hh (by simp; omega)
  let y := (outer A).concat v
  refine ⟨panel _ r.good, fun f hf => ⟨gain v _ f (hf.symm ▸ he) (hf.symm ▸ hs) (hf.symm ▸ m), ?_⟩⟩
  intro H s t
  let z := y.relabel (letters D B)
  have rz : z.Range a := ⟨r.dull, r.spreads.relabel _⟩
  let x := s.pt A z
  refine ⟨x, t.valued.capped A rz, ?_, fun i => ?_⟩
  · have l := t.apart
    have e : s.pt (panel _ r.good).i (panel _ r.good).P = H.rep D x :=
      t.stack D _ (fun _ => rz.good)
    rw [Panel.Q, t.perm _ _ _ (panel _ r.good).good, e] at l
    exact l
  · have aux (j) : shift (H.mix (k j) x) (-(100 * h)) ≤ x := by
      have sub : (z.mix (k j)).shift (-(100 * h)) ≤ z :=
        le_of_columns fun c => (column_le (b j) c).relabel _
      have u := t.mono ((rz.good.mix (k j)).shift _) rz.good sub
      rwa [t.shift _ _ (rz.good.mix _), t.mix _ _ rz.good] at u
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
