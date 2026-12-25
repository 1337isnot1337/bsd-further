/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Column
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.PressureStack
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.ColumnMaps
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Call and degree of sums and columns

For any two frames with bounded-above degrees, the call of their sum
is the sum of calls. A column chart with bounded-above one-row degree
has call in columns proportional to their count. Both are the additivity
of the call on stable stacks, `Chart.Stable.H_sum`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Chart
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Length]
variable {S T : Shell C} {d : Chart S ℝ} {e : Chart T ℝ}

namespace Corr

variable {A : S.F} {B : T.F} {f : C.Arr} (h : d.Corr e A B f) (hd : d.Law)
include h hd

theorem score_map {x} (hx : d.Reg A x) (t) : (e.D B).score t (f.map x) = (d.D A).score t x := by
  unfold Deg.score
  rw [h.iso.mono.len_map (by rw [h.on.src]; exact hd.le hx)]
  exact congrArg (· - _) (h.eq hx)

end Corr

namespace Law

variable (hd : d.Law) {A B : S.F}
include hd

omit [C.Length] in
lemma ok_of_feasible (h : (d.D A).Feasible) : S.Ok A :=
  hd.ok h.nonempty.choose_spec

omit [C.Length] in
theorem feasible_plus (ha : (d.D A).Feasible) (hb : (d.D B).Feasible)
    : (d.D (S.plus A B)).Feasible :=
  (hd.stable_pair (hd.ok_of_feasible ha) (hd.ok_of_feasible hb)).feasible hd (by simp [ha, hb])

theorem H_plus (ha : (d.D A).Feasible) (hb : (d.D B).Feasible) (t)
    : (d.D (S.plus A B)).H t = (d.D A).H t + (d.D B).H t := by
  simpa [add_comm] using (hd.stable_pair (hd.ok_of_feasible ha) (hd.ok_of_feasible hb)).H_sum hd
    (by simp [ha, hb]) t

end Law

variable {W : C.Ob} {c : Chart W.columnShell ℝ}

theorem _root_.OAI.NumberTheory.BSD.RADCOM.Sheet.Ob.Col.rk_total (A : W.Col)
    : A.total.rk = Nat.card A.I * W.rk := by
  let := Fintype.ofFinite A.I
  rw [Ob.Col.total, Stack.rk_total]
  simp only [A.part, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

namespace Columns

variable (hc : c.Columns) (hl : c.Law)
include hc hl

omit [C.Length] in
theorem d_card (A : W.Col) : c.d A = Nat.card A.I * c.d W.oneCol := by
  let := Fintype.ofFinite A.I
  simp [(hc.stable A).d_eq hl]

omit [C.Length] in
theorem feasible (ha : c.row.Feasible) (A : W.Col) : (c.D A).Feasible :=
  (hc.stable A).feasible hl fun _ => ha

theorem H (ha : c.row.Feasible) (A : W.Col) (t) : (c.D A).H t = Nat.card A.I * c.row.H t := by
  let := Fintype.ofFinite A.I
  simp [(hc.stable A).H_sum hl (fun _ => ha) t]

end Columns
end OAI.NumberTheory.BSD.RADCOM.Chart
