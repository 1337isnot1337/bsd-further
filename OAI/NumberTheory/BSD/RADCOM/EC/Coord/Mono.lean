/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Mono
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Condition
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.OverX
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Mono
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Natural
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Galois
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Basis

/-! # Monomial coordinates; fields of definition -/

public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG AG.Space

variable (E : Curve) (n : ℕ)

def monoFrame : Frame (E.X KB) (Pole n) := Frame.ofSec (E.mono KB)

theorem monoFrame_basis : (E.monoFrame n).Basis :=
  Frame.basis_of_linearIndependent (E.mono_linearIndependent KB n)

theorem monoFrame_for : (E.monoFrame n).For (n • E.theta KB) :=
  (E.monoFrame_basis n).isFor (E.mono_mem KB) (by
    intro s hs
    obtain ⟨c, h⟩ := E.mono_expansion KB hs
    exact ⟨c, h.symm⟩)

variable {F : NF}

theorem over_mono {n : ℕ} (p : Pole n) : (E.mono KB p).Over F := fun σ _ =>
  E.extend_mono σ.toRingHom p

theorem monoFrame_over : (E.monoFrame n).Over F := (E.monoFrame_basis n).over (E.over_mono)

variable {n} {s : (E.X KB).Fn}

theorem sum_monoFrame_coord (hs : s ∈ (n • E.theta KB).sects)
    : ∑ p, (E.monoFrame n).coord s p • E.mono KB p = s :=
  (E.monoFrame_for n).synth_coord hs

theorem monoFrame_coord_mem (hs : s ∈ (n • E.theta KB).sects) (hF : s.Over F) (p)
    : (E.monoFrame n).coord s p ∈ F :=
  (E.monoFrame_over n).coord_mem (E.monoFrame_for n) hs hF p

theorem monoFrame_coord_jet
    (hs : s ∈ (n • E.theta KB).sects) (p : Pole n) (hv : E.Van 0 (n - p.val) s)
    : (E.monoFrame n).coord s p = E.jet 0 (n - p.val) s :=
  (jet_eq_mono_coeff p hv (E.sum_monoFrame_coord hs)).symm

theorem Pole.xp_yp_injective (n : ℕ)
    : Function.Injective (fun p : Pole n => (xp p.val, yp p.val)) := by
  intro p q h
  obtain ⟨hx, hy⟩ := Prod.mk.inj h
  apply Pole.ext
  exact (xp_yp p.ne_one).symm.trans (by rw [hx, hy]; exact xp_yp q.ne_one)

theorem mono_at_point (p : Pole n) {P : E.Point KB} (hP : P ≠ 0)
    : E.mono KB p (R := LR.self KB) P.toProj = P.x ^ xp p.val * P.y ^ yp p.val := by
  rw [mono_apply, ← Point.affine_xy hP]
  simp

theorem monoFrame_coord_eval (hs : s ∈ (n • E.theta KB).sects) {P : E.Point KB} (hP : P ≠ 0)
    : ∑ p : Pole n, (E.monoFrame n).coord s p * P.x ^ xp p.val * P.y ^ yp p.val
      = @s (LR.self KB) P.toProj := by
  calc
    _ = (∑ p : Pole n, (E.monoFrame n).coord s p • E.mono KB p) (R := LR.self KB) P.toProj := by
      rw [Fn.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fn.smul_apply, E.mono_at_point p hP, mul_assoc]
      rfl
    _ = _ := by rw [E.sum_monoFrame_coord hs]

/-! ## Point evaluation and jets -/

theorem over_points_iff (P : E.Point KB) : (E.points KB P).Over F ↔ P ∈ E.rational F := by
  rw [over_points_iff_map, rational_iff_fix]
  rfl

theorem jet_gal (hs : s ∈ (n • E.theta KB).sects) (σ : Gal(KB/ℚ)) (P : E.Point KB) (i : ℕ)
    : E.jet (E.gal σ P).toProj i ((E.X KB).twist σ s) = σ (E.jet P.toProj i s) := by
  have he : (E.gal σ P).toProj = P.toProj.map σ.toRingHom := P.toProj_map σ.toRingHom
  rw [he]
  exact jet_extend P.toProj hs σ.toRingHom i

theorem jet_mem
    (hs : s ∈ (n • E.theta KB).sects) (hF : s.Over F)
    {P : E.Point KB} (hp : P ∈ E.rational F)
    (i : ℕ)
    : E.jet P.toProj i s ∈ F := by
  rw [F.mem_iff_fix]
  intro σ hσ
  rw [← jet_gal _ hs, hF σ hσ, (E.rational_iff_fix F P).mp hp σ hσ]

theorem eval_mem
    (hs : s ∈ (n • E.theta KB).sects) (hF : s.Over F) {P : E.Point KB} (hp : P ∈ E.rational F)
    : @s (LR.self KB) P.toProj ∈ F :=
  jet_zero P.toProj hs ▸ E.jet_mem hs hF hp 0

end OAI.NumberTheory.BSD.RADCOM.Curve
