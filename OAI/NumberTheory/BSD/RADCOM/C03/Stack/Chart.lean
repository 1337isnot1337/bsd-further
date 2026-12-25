/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Amp
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.ChartTheory
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Restriction

/-!
# Stack and column bridge with chart language

* `ampChart` is a restriction of `chart`, lawful with columns,
  compatible with box products.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Strict]
variable {A B C : W.C.Ob} {X Y Z : W.G.Ob}

/-! ## Column chart -/

omit [W.Strict] in
@[simp] theorem ampChart_D (p : X.Col) :
    (W.ampChart X A).D p = W.D (W.amp p A) := rfl

namespace Form
variable {W} (h : W.Form A X)
include h

theorem ampChart_restriction :
    (W.ampChart X A).Restriction W.chart (fun p => W.amp p A) where
  ok {p} := ⟨fun _ => trivial, fun _ => (h.amp p).bundle⟩
  eta p := (h.amp p).eta
  plus p q := h.amp_plus p q
  D _ := rfl

theorem ampChart_integral {p q : X.Col} {f : W.G.Arr} :
    (W.ampChart X A).Integral p q f ↔ W.Integral (W.amp p A) (W.amp q A) f :=
  h.ampChart_restriction.integral.symm.trans (chart_integral W)

theorem ampChart_law :
    (W.ampChart X A).Law :=
  h.ampChart_restriction.law (chart_law W)

theorem ampChart_columns :
    (W.ampChart X A).Columns where
  inc p i := by
    rw [h.ampChart_integral, h.amp_oneCol]
    exact (h.stable_amp p).inc i
  pr p i := by
    rw [h.ampChart_integral, h.amp_oneCol]
    exact (h.stable_amp p).pr i

theorem ampChart_boxed (k : W.Form B Y)
    {f : W.G.Arr} (hf : f :ₒ Z ⟶ X * Y) (hi : f.Iso)
    (e : W.Isom C (A * B) f) :
    (W.ampChart X A).Boxed (W.ampChart Y B) (W.ampChart Z C) (columnBox hf hi) := by
  refine h.ampChart_restriction.boxed k.ampChart_restriction
    (e.form_left hf.src).ampChart_restriction ?_ (chart_monoidal W).toBoxed
  intro p q
  exact (e.amp_repart (p.tensor q) hf hi).trans (h.amp_tensor k p q)

end Form
end OAI.NumberTheory.BSD.RADCOM.Coh
