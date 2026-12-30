/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer

/-!
# Hard constraints

For an upper constraint `x ≤ a`, penalize `gap x a` and pass to the
limit in pressure. For a lower constraint `a ≤ x`, penalize `gap a x`
and pass to the limit in the least optimizer. In both cases, a fixed
lower bound attained for arbitrarily large weights survives at the
limit of the optimizers and forces the gap to vanish.

Unlike the two-endpoint clamping lemma with regular endpoints, here
we allow a nonregular target and require closed law. No compactness
assumption: limits by rank completeness and monotonicity.

See also usc of hard-constrained pressure as function of the target
(end of file).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology

variable {L ι : Type*} [ValLat L] [Fintype ι]
variable {D : Deg L ℝ} {p : Pens ι L} {a : L}

section Algebra

lemma pObj_push' (D : Deg L ℝ) (p : Pens ι L) (w : ℝ) (a : L) (t : ℝ) (x : L) :
    D.pObj (p.push w a) (t+w) x =
      D.pObj p t x - w * gap a x + w * len a := by
  rw [pObj_push,pObj_add_width,gap,gap,inf_comm a x]
  ring

lemma deg_penalize_push (D : Deg L ℝ) (p : Pens ι L) (w : ℝ) (a x : L) :
    (D.penalize (p.push w a)).deg x = (D.penalize p).deg x - w * gap x a := by
  rw [deg_penalize, deg_penalize, Pens.loss_push]
  abel

namespace Sortable
variable (h : D.Sortable) (hp : p.Nonneg) {v w : ℝ}
include h hp

lemma sortLe_push (hw : 0 ≤ w) (l : v ≤ w) (a : L) :
    (D.penalize (p.push w a)).SortLe (D.penalize (p.push v a)) 0 := by
  refine SortLe.of_increment (h.penalize (hp.push hw a)) (fun _ => .rfl) ?_
  intro x y _ _ lxy
  simp only [deg_penalize_push]
  linear_combination mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (gap_mono_left lxy a))

lemma sortLe_push' (hv : 0 ≤ v) (l : v ≤ w) (a : L) :
    (D.penalize (p.push v a)).SortLe (D.penalize (p.push w a)) (v-w) := by
  refine SortLe.of_increment (h.penalize (hp.push hv a)) (fun _ => .rfl) ?_
  intro x y _ _ lxy
  have lab : gap y a - gap x a ≤ len y - len x := by
    rw [← gap_of_ge lxy]
    exact sub_le_iff_le_add.mpr (gap_triangle ..)
  simp only [deg_penalize_push]
  linear_combination mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr lab)

lemma sortLe_hard' (a : L) (w : ℝ) :
    (D.penalize (p.push w a)).SortLe ((D.restrict (a ≤ ·)).penalize p) w where
  inf hx hy := h.inf hx hy.1
  sup hx hy := ⟨h.sup hx hy.1,hy.2.trans le_sup_right⟩
  le {x y} hx hy := by
    have e : gap (x ⊓ y) a = gap x a - gap x y := by
      rw [gap,gap,gap,inf_assoc,inf_eq_right.mpr hy.2]
      abel
    rw [deg_penalize_push,deg_penalize_push,e]
    change _ + (D.penalize p).deg y + _ ≤ _ + (D.penalize p).deg (x ⊔ y)
    linear_combination (h.penalize hp).supermod (x := x) (y := y) hx hy.1

end Sortable

end Algebra

variable [OrderBot L] [LenZero L]

namespace Feasible
variable (h : D.Feasible)
include h

lemma hard_le (ne : ∃ x, D.Reg x ∧ x ≤ a) (p : Pens ι L) (t w : ℝ) :
    (D.restrict (· ≤ a)).P p t ≤ D.P (p.push w a) t := by
  rw [h.P_restrict_le_iff ne]
  intro x hx l
  simpa [pObj_push,gap_of_le l] using h.pObj_le_P (p.push w a) t hx

lemma hard_le' (ne : ∃ x, D.Reg x ∧ a ≤ x) (p : Pens ι L) (t w : ℝ) :
    (D.restrict (a ≤ ·)).P p t ≤ D.P (p.push w a) (t+w) - w * len a := by
  rw [h.P_restrict_le_iff ne]
  intro x hx l
  rw [le_sub_iff_add_le]
  simpa [pObj_push',gap_of_le l] using h.pObj_le_P (p.push w a) (t+w) hx

end Feasible

open scoped DistRank
variable [MetricSpace L] [DistRank L]

namespace ClosedLaw
variable (h : D.ClosedLaw) (hp : p.Nonneg)
include h hp

private lemma limit_constraint (δ : L → ℝ) (δc : Continuous δ) (δnn : ∀ y, 0 ≤ δ y)
    {f : ℝ → L} {x : L} (tf : Tendsto f atTop (𝓝 x)) {t c : ℝ}
    (bound : ∃ᶠ w in atTop, D.Reg (f w) ∧ c ≤ D.pObj p t (f w) - w * δ (f w)) :
    D.Reg x ∧ δ x = 0 ∧ c ≤ D.pObj p t x := by
  have large := bound.and_eventually (eventually_gt_atTop (0 : ℝ))
  -- The penalty cannot exceed the difference between free pressure and c.
  have zero : δ x = 0 := by
    refine le_antisymm ?_ (δnn x)
    refine le_of_tendsto_of_tendsto_of_frequently (δc.continuousAt.tendsto.comp tf)
      (tendsto_id.const_div_atTop (D.P p t - c)) ?_
    refine large.mono fun w hlarge => ?_
    obtain ⟨⟨reg, le⟩, hw⟩ := hlarge
    apply (le_div_iff₀' hw).mpr
    exact le_sub_comm.mpr (le.trans (sub_le_sub (h.pObj_le_P p t reg) le_rfl))
  -- Shifting before penalizing gives exactly the objective at width t.
  have usc := ((h.shift t).penalize hp).usc
  have hx : D.Reg x ∧ c ≤ D.pObj p t x := by
    refine usc.mem_of_frequently_of_tendsto ?_ (tf.prodMk_nhds tendsto_const_nhds)
    refine large.mono fun w hlarge => ?_
    obtain ⟨⟨reg, le⟩, hw⟩ := hlarge
    exact ⟨reg, le.trans (sub_le_self _ (mul_nonneg hw.le (δnn _)))⟩
  exact ⟨hx.1, zero, hx.2⟩

variable [IicComplete L]

lemma antitoneOn_PHi_push (a : L) (t : ℝ) :
    AntitoneOn (fun w => D.PHi (p.push w a) t) (Ici 0) := by
  intro v hv w hw l
  unfold PHi
  exact (h.sortLe_push hp hw l a).hi (h.penalize (hp.push hw a))
    (h.penalize (hp.push hv a)) (by linarith)

lemma monotoneOn_PLo_push (a : L) (t : ℝ) :
    MonotoneOn (fun w => D.PLo (p.push w a) (t+w)) (Ici 0) := by
  intro v hv w hw l
  unfold PLo
  exact (h.sortLe_push' hp hv l a).lo (h.penalize (hp.push hv a))
    (h.penalize (hp.push hw a)) (by linarith)

lemma PLo_le_hard (ne : ∃ x, D.Reg x ∧ a ≤ x) (t : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    D.PLo (p.push w a) (t+w) ≤ (D.restrict (a ≤ ·)).PLo p t := by
  unfold PLo
  exact (h.sortLe_hard' hp a w).lo (h.penalize (hp.push hw a))
    ((h.restrict_ge ne).penalize hp) (by linarith)

lemma tendsto_P_push (ne : ∃ x, D.Reg x ∧ x ≤ a) (t : ℝ) :
    Tendsto (fun w => D.P (p.push w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).P p t)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · exact fun _ hb => Eventually.of_forall fun w => hb.trans_le (h.hard_le ne p t w)
  intro b hb
  -- If the soft pressure reaches b arbitrarily late, so does a hard competitor.
  by_contra hbad
  let f w := D.PHi (p.push w a) t
  have mono : Antitone (fun w : Ici (0 : ℝ) => f w) :=
    fun v w l => h.antitoneOn_PHi_push hp a t v.property w.property l
  obtain ⟨x, tx⟩ := IicComplete.antitone mono
  have tf : Tendsto f atTop (𝓝 x) := tendsto_comp_val_Ici_atTop.mp tx
  have bound : ∃ᶠ w in atTop, D.Reg (f w) ∧ b ≤ D.pObj p t (f w) - w * gap (f w) a := by
    refine ((not_eventually.mp hbad).and_eventually (eventually_ge_atTop 0)).mono ?_
    intro w hw
    have opt := h.PHi_opt (hp.push hw.2 a) t
    rw [← pObj_push]
    exact ⟨opt.reg, (le_of_not_gt hw.1).trans opt.eq.ge⟩
  obtain ⟨reg, zero, le⟩ := h.limit_constraint hp (fun y => gap y a)
    (continuous_id.gap continuous_const) (fun y => gap_nonneg y a) tf bound
  exact hb.not_ge (le.trans (h.pObj_le_P_restrict p t reg (gap_eq_zero.mp zero)))

lemma tendsto_PLo_push (ne : ∃ x, D.Reg x ∧ a ≤ x) (t : ℝ) :
    Tendsto (fun w => D.PLo (p.push w a) (t + w)) atTop (𝓝 ((D.restrict (a ≤ ·)).PLo p t)) := by
  let f w := D.PLo (p.push w a) (t+w)
  have mono : Monotone (fun w : Ici (0 : ℝ) => f w) :=
    fun v w l => h.monotoneOn_PLo_push hp a t v.property w.property l
  have bdd : BddAbove (range fun w : Ici (0 : ℝ) => f w) := by
    refine ⟨(D.restrict (a ≤ ·)).PLo p t, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact h.PLo_le_hard hp ne t w.property
  obtain ⟨x, tx⟩ := IicComplete.monotone mono bdd
  have tf : Tendsto f atTop (𝓝 x) := tendsto_comp_val_Ici_atTop.mp tx
  have bound : ∀ᶠ w in atTop, D.Reg (f w) ∧
      (D.restrict (a ≤ ·)).P p t ≤ D.pObj p t (f w) - w * gap a (f w) := by
    filter_upwards [eventually_ge_atTop 0] with w hw
    have opt := h.PLo_opt (hp.push hw a) (t + w)
    refine ⟨opt.reg, (h.hard_le' ne p t w).trans ?_⟩
    rw [sub_le_iff_le_add, ← pObj_push']
    exact opt.eq.ge
  obtain ⟨reg, zero, le⟩ := h.limit_constraint hp (gap a) (continuous_const.gap continuous_id)
    (gap_nonneg a) tf bound.frequently
  have ha := gap_eq_zero.mp zero
  have opt : (D.restrict (a ≤ ·)).POpt p t x :=
    ⟨⟨reg, ha⟩, (h.pObj_le_P_restrict p t reg ha).antisymm le⟩
  have e := ((h.restrict_ge ne).PLo_le hp opt).antisymm
    (le_of_tendsto tf ((eventually_ge_atTop (0 : ℝ)).mono fun _ hw => h.PLo_le_hard hp ne t hw))
  exact e.symm ▸ tf

omit hp

lemma tendsto_P_single (ne : ∃ x, D.Reg x ∧ x ≤ a) (t : ℝ) :
    Tendsto (fun w => D.P (.single w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).H (-t))) := by
  simpa [Pens.push,P_append] using h.tendsto_P_push Pens.empty_nonneg ne t

/-! ### Upper semicontinuity -/

variable {α : Type*} [TopologicalSpace α] {f : α → Pens ι L} {g : α → L} {t : α → ℝ}

lemma usc_P_le (ne : ∀ i, ∃ x, D.Reg x ∧ x ≤ g i)
    (nn : ∀ i, (f i).Nonneg) (hf : Continuous f) (hg : Continuous g) (ht : Continuous t) :
    UpperSemicontinuous fun i => (D.restrict (· ≤ g i)).P (f i) (t i) := by
  intro i b hb
  obtain ⟨w, hw⟩ := ((h.tendsto_P_push (nn i) (ne i) (t i)).eventually (gt_mem_nhds hb)).exists
  have c : Continuous fun i => D.P ((f i).push w (g i)) (t i) :=
    h.continuous_P' (Pens.continuous_push hf continuous_const hg) ht
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds hw)] with j hj
  exact (h.hard_le (ne j) _ _ w).trans_lt hj

end ClosedLaw

namespace Good
variable [IicComplete L] (h : D.Good)
include h

lemma tendsto_P_single (a : L) (t : ℝ) :
    Tendsto (fun w => D.P (.single w a) t) atTop (𝓝 ((D.restrict (· ≤ a)).H (-t))) :=
  h.closedLaw.tendsto_P_single ⟨_,h.bot,bot_le⟩ t

end Good
end OAI.NumberTheory.BSD.RADCOM.Deg
