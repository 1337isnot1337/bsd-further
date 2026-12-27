/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Rational
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Codomain

/-!
# Lattice of forms

In the strict category, forms are simply bundles, and their order
is `W.Below`. Commensurability (`W.Comm`) is rationality of the
generic identity, or equivalently existence of a common subform.

Meets and joins exist for commensurable forms, as domain and codomain
of the identity between them. Degree is a strictly increasing valuation
on each lattice component, inducing metric `W.formDist`.

We work unpacked throughout.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}

theorem Comm.eta (h : W.Comm A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem Comm.r (h : W.Comm A B) : W.r A = W.r B := by rw [Coh.r,Coh.r,h.eta]

/-- The meet of commensurable forms is the largest subform of A
on which the generic identity into B is integral. -/
@[expose] noncomputable def meet (W : Coh) (A B : W.C.Ob) : W.C.Ob :=
  W.domain A B (W.η.ob A).id

/-- The join of commensurable forms is the smallest enlargement of B
that makes the generic identity from A integral. -/
@[expose] noncomputable def join (W : Coh) (A B : W.C.Ob) : W.C.Ob :=
  W.codomain A B (W.η.ob A).id

variable [W.Strict]

theorem Below.comm (h : W.Below A B) : W.Comm A B := ⟨h.toIntegral.rational⟩

theorem Bundle.comm (a : W.Bundle A) : W.Comm A A := a.below.comm

theorem Below.comm_right (h : W.Below C A) (k : W.Below C B) : W.Comm A B := by
  constructor
  rw [← h.eta]
  exact h.rational k.toIntegral

namespace Comm

variable (h : W.Comm A B)
include h

theorem trans (k : W.Comm B C) : W.Comm A C := by
  have r := k.toRational.comp h.toRational
  rw [Arr.id_comp h.on.tgt] at r
  exact ⟨r⟩

theorem gap_le_iff : W.formGap A B ≤ 0 ↔ W.Below A B :=
  h.pole_le_iff.trans ⟨Below.mk,Below.toIntegral⟩

theorem gap_triangle (k : W.Comm B C) :
    W.formGap A C ≤ W.formGap A B + W.formGap B C := by
  have le := k.pole_comp h.toRational
  rw [Arr.id_comp h.on.tgt, add_comm] at le
  exact le

/-! ## Meets and joins -/

theorem meet_left : W.Below (W.meet A B) A :=
  h.toRational.below

theorem meet_right : W.Below (W.meet A B) B := by
  constructor
  rw [h.meet_left.eta]
  exact h.toRational.integral

theorem symm : W.Comm B A :=
  h.meet_right.comm_right h.meet_left

theorem join_left : W.Below A (W.join A B) :=
  ⟨h.integral_codomain⟩

theorem join_right : W.Below B (W.join A B) :=
  h.below_codomain

end Comm

theorem Below.comm_left (h : W.Below A C) (k : W.Below B C) : W.Comm A B :=
  h.comm.trans k.comm.symm

theorem Below.meet (h : W.Below C A) (k : W.Below C B) : W.Below C (W.meet A B) := by
  rw [Coh.meet, ← h.eta]
  exact h.below_domain k.toIntegral

theorem Below.join (h : W.Below A C) (k : W.Below B C) : W.Below (W.join A B) C :=
  ((h.comm_left k).integral_codomain_iff k).mp h.toIntegral

namespace Comm

variable (h : W.Comm A B)
include h

theorem below_meet : W.Below C (W.meet A B) ↔ W.Below C A ∧ W.Below C B :=
  ⟨fun x => ⟨x.trans h.meet_left, x.trans h.meet_right⟩, fun x => x.1.meet x.2⟩

theorem domain_eq : W.domain A B (W.η.ob A).id = W.meet A B :=
  rfl

theorem codomain_eq : W.codomain A B (W.η.ob A).id = W.join A B :=
  rfl

theorem gap_meet : W.formGap A B = W.d A - W.d (W.meet A B) :=
  h.pole_eq

theorem d_meet : W.d (W.meet A B) = W.d A - W.formGap A B := by
  rw [h.gap_meet, sub_sub_cancel]

theorem d_join : W.d (W.join A B) = W.d B + W.formGap A B :=
  h.d_codomain

theorem gap_join : W.formGap A B = W.d (W.join A B) - W.d B := by
  rw [h.d_join, add_sub_cancel_left]

theorem valuation : W.d (W.join A B) + W.d (W.meet A B) = W.d A + W.d B := by
  rw [h.d_join, h.d_meet]; ring

theorem integral_meet :
    W.Integral C (W.meet A B) f ↔ W.Integral C A f ∧ W.Integral C B f := by
  refine ⟨fun i => ⟨i.grow h.meet_left,i.grow h.meet_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.domain_eq, ← h.integral_comp_iff i, Arr.id_comp i.on.tgt]
  exact j

theorem integral_join :
    W.Integral (W.join A B) C f ↔ W.Integral A C f ∧ W.Integral B C f := by
  refine ⟨fun i => ⟨i.shrink h.join_left,i.shrink h.join_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.codomain_eq, ← h.integral_postcomp_iff j, Arr.comp_id i.on.src]
  exact i

theorem epi_join :
    ((W.incl A (W.join A B)).copair (W.incl B (W.join A B))).Epi :=
  h.epi_lift_copair

end Comm

/-! ## Forms in a common ambient form -/

namespace Below

variable (h : W.Below A C) (k : W.Below B C)
include h k

theorem meet_below : W.Below (W.meet A B) C :=
  (h.comm_left k).meet_left.trans h

theorem im_meet :
    (W.incl (W.meet A B) C).im = (W.incl A C).im ⊓ (W.incl B C).im := by
  have m := h.comm_left k
  refine le_antisymm (le_inf (m.meet_left.im_mono h) (m.meet_right.im_mono k)) ?_
  have i := h.fullCut.inf k.fullCut
  rw [← i.im_incl, ← i.below.below_iff (h.meet_below k), m.below_meet,
    i.below.below_iff h, i.below.below_iff k, i.im_incl]
  exact ⟨inf_le_left,inf_le_right⟩

theorem im_join :
    (W.incl (W.join A B) C).im = (W.incl A C).im ⊔ (W.incl B C).im := by
  have m := h.comm_left k
  have j := h.join k
  rwₒ [← m.epi_join.im_comp (show _ = (W.incl (W.join A B) C).src by wt),
    Arr.comp_copair, j.incl_incl m.join_left, j.incl_incl m.join_right, Arr.im_copair]

theorem gap_im :
    W.charge.gap (W.incl A C).im (W.incl B C).im = W.formGap A B := by
  rw [Charge.gap, ← h.im_meet k, h.charge_im, (h.meet_below k).charge_im,
    (h.comm_left k).gap_meet]

end Below

namespace FullCut
variable {U V : W.C.Cut} (h : W.FullCut A U) (k : W.FullCut A V)
include h k

theorem formGap : W.formGap (A.sub U) (A.sub V) = W.charge.gap U V := by
  rw [← h.below.gap_im k.below, h.im_incl, k.im_incl]

end FullCut

namespace Below

variable (h : W.Below A B)
include h

end Below

/-! ## Changing forms -/

namespace Rational

variable (r : W.Rational A B f)
include r

end Rational

namespace Comm

variable (h : W.Comm A B)
include h

theorem reg_iff : W.Reg A X ↔ W.Reg B X :=
  h.meet_left.reg_iff.symm.trans h.meet_right.reg_iff

variable (x : W.Reg A X)
include x

end Comm
end OAI.NumberTheory.BSD.RADCOM.Coh
