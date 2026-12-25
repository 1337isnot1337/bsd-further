/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.ChartTheory
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Stack
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# The total bundle

* `stable_stack`: actual bundle stacks induce stable generic stacks.
* `stable_total`: any tuple of forms on the summands induces a stable
  form on the total of a stack (strictness).
* `chart_stable`: stable stacks are those of the tautological chart, which gives
  `Stable.reg_box_iff`, `Stable.deg_box` and `Stable.echelon`.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh)
variable {ι κ : Type*}
variable {A B : W.C.Ob} {X : W.G.Ob}

/-! ## Stable bundle on a stack -/

section
variable [Finite ι]

theorem stable_stack (r : W.C.Stack ι)
    (h : ∀ i, W.Bundle (r.part i)) :
    W.Stable (r.map W.η) r.part r.total :=
  let b := (W.bundle_stack_iff r).mpr h
  ⟨b.form, fun i => (h i).form,
    fun i => W.integral_eta (h i) b (r.inc_on i),
    fun i => W.integral_eta b (h i) (r.pr_on i)⟩

variable [W.Strict] {a : ι → W.C.Ob} {x : ι → W.G.Ob}

theorem stable_stack_canon (h : ∀ i, W.Form (a i) (x i)) :
    W.Stable (stack x) a (stack a).total := by
  have k := W.stable_stack (stack a) (fun i => (h i).bundle)
  rw [W.η.map_stack, funext (fun i => (h i).eta)] at k
  exact k

theorem total_stack (h : ∀ i, W.Form (a i) (x i)) :
    W.total (stack x) a = (stack a).total :=
  (W.stable_stack_canon h).total_eq

theorem stable_total (s : W.G.Stack ι) (h : ∀ i, W.Form (a i) (s.part i)) :
    W.Stable s a (W.total s a) :=
  (W.stable_stack_canon h).total_compare rfl

end

/-! ## Regular cuts and degrees

A stable bundle stack is a stable stack of the tautological chart, so the chart
theorems about regular boxes, degrees and echelons apply. -/

section
variable [W.Strict]

theorem chart_stable [Finite ι] {s : W.G.Stack ι} {a : ι → W.C.Ob} :
    W.chart.Stable s a A ↔ W.Stable s a A := by
  constructor
  · intro h
    have hi : ∀ i, W.Integral (a i) A (s.inc i) :=
      fun i => (chart_integral W).mp (h.inc i)
    exact ⟨⟨h.ok, h.total.symm⟩,
      fun i => (hi i).form_left (s.inc_on i).src,
      hi, fun i => (chart_integral W).mp (h.pr i)⟩
  · intro h
    exact ⟨h.bundle, h.eta.symm, fun i => (chart_integral W).mpr (h.inc i),
      fun i => (chart_integral W).mpr (h.pr i)⟩

end

theorem r_stack [Fintype ι] (r : W.C.Stack ι) :
    W.r r.total = ∑ i, W.r (r.part i) :=
  (r.map W.η).rk_total

theorem d_stack [Fintype ι] (r : W.C.Stack ι) :
    W.d r.total = ∑ i, W.d (r.part i) :=
  r.charge_total W.charge

namespace Stable
variable {W} [W.Strict] {a : ι → W.C.Ob} {U : ι → W.G.Cut} {Y : W.G.Cut}

section
variable [Finite ι] {s : W.G.Stack ι} (h : W.Stable s a A)
include h

omit [W.Strict] in
theorem reg_pr (hy : W.Reg A Y) (i) : W.Reg (a i) ((s.pr i).map Y) :=
  (h.pr i).reg_map hy

theorem reg_box (hu : ∀ i, W.Reg (a i) (U i)) : W.Reg A (s.box U) :=
  (W.chart_stable.mpr h).box W.chart_law hu

theorem reg_box_iff (hu : ∀ i, U i ≤ (s.part i).full) :
    W.Reg A (s.box U) ↔ ∀ i, W.Reg (a i) (U i) :=
  (W.chart_stable.mpr h).reg_box_iff W.chart_law hu

theorem echelon (hy : W.Reg A Y) :
    W.Reg A (s.echelon Y) ∧ W.deg A Y ≤ W.deg A (s.echelon Y) :=
  have k := W.chart_stable.mpr h
  ⟨k.echelon W.chart_law hy, k.le_echelon W.chart_law hy⟩

end

variable [Fintype ι] {s : W.G.Stack ι} (h : W.Stable s a A)
include h

theorem deg_box (hu : ∀ i, W.Reg (a i) (U i)) :
    W.deg A (s.box U) = ∑ i, W.deg (a i) (U i) :=
  (W.chart_stable.mpr h).deg_box W.chart_law hu

omit [W.Strict] in
theorem d_eq : W.d A = ∑ i, W.d (a i) :=
  W.d_stack h.stack

end Stable

end OAI.NumberTheory.BSD.RADCOM.Coh
