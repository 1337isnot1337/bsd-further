/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Defs
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Basic

/-!
# Induced charts

A chart `c` is induced by `e` along an additive map `φ` of frames if validity, objects, and
degrees on all cuts of `A` are those of `φ A`. Since `φ` commutes with direct sums, degrees
of graphs agree as well, so rational, integral and tight arrows for `c` are those for `e`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet

variable {G : Sheet} {S T : Shell G}

/-- `c` is the pullback of `e` along the map `φ` of frames. -/
structure Induced {V : Type*} (c : Chart S V) (e : Chart T V) (φ : S.F → T.F) : Prop where
  ok {A} : S.Ok A ↔ T.Ok (φ A)
  eta (A) : S.η A = T.η (φ A)
  same (A) : (c.D A).Same (e.D (φ A))
  plus (A B) : φ (S.plus A B) = T.plus (φ A) (φ B)

namespace Induced

variable {φ : S.F → T.F} {A B : S.F} {X : G.Cut}

section
variable {V : Type*} {c : Chart S V} {e : Chart T V} (h : c.Induced e φ)
include h

theorem reg : c.Reg A X ↔ e.Reg (φ A) X := (h.same A).iff X

theorem deg (hx : c.Reg A X) : c.deg A X = e.deg (φ A) X := (h.same A).eq hx

theorem deg' (hx : e.Reg (φ A) X) : c.deg A X = e.deg (φ A) X := h.deg (h.reg.mpr hx)

end

variable {c : Chart S ℝ} {e : Chart T ℝ} {f : G.Arr} (h : c.Induced e φ)
include h

theorem rational : c.Rational A B f ↔ e.Rational (φ A) (φ B) f := by
  have q : c.Reg (S.plus A B) f.graph ↔ e.Reg (T.plus (φ A) (φ B)) f.graph := by
    rw [h.reg, h.plus]
  constructor
  · intro hf
    exact ⟨h.ok.mp hf.ok_src, h.ok.mp hf.ok_tgt,
      by rw [← h.eta, ← h.eta]; exact hf.on, q.mp hf.reg⟩
  · intro hf
    exact ⟨h.ok.mpr hf.ok_src, h.ok.mpr hf.ok_tgt,
      by rw [h.eta, h.eta]; exact hf.on, q.mpr hf.reg⟩

variable (he : e.Law)
include he

theorem d (ha : S.Ok A) : c.d A = e.d (φ A) := by
  rw [Chart.d, Chart.d, h.eta, h.deg' (he.full (h.ok.mp ha))]

theorem pole (hf : c.Rational A B f) : c.pole A B f = e.pole (φ A) (φ B) f := by
  rw [Chart.pole, Chart.pole, h.d he hf.ok_src, h.deg hf.reg, h.plus]

theorem integral : c.Integral A B f ↔ e.Integral (φ A) (φ B) f := by
  constructor
  · intro hf
    exact ⟨h.rational.mp hf.toRational, (h.pole he hf.toRational).symm.trans hf.pole_eq⟩
  · intro hf
    have r := h.rational.mpr hf.toRational
    exact ⟨r, (h.pole he r).trans hf.pole_eq⟩

theorem tight : c.Tight A B f ↔ e.Tight (φ A) (φ B) f := by
  constructor
  · intro hf
    have hi := (h.integral he).mp hf.toIntegral
    refine ⟨hi, ?_⟩
    rw [← h.deg' (hi.ker he), ← h.deg' (hi.im he), hf.deg_ker_im, h.d he hf.ok_src]
  · intro hf
    have hi := (h.integral he).mpr hf.toIntegral
    refine ⟨hi, ?_⟩
    rw [h.deg' (hf.ker he), h.deg' (hf.im he), hf.deg_ker_im, h.d he hi.ok_src]

end Induced
end OAI.NumberTheory.BSD.RADCOM.Chart
