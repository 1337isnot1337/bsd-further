/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Open and closed upper tails, stochastic comparison

The right derivative of a call is minus the open upper tail mass.
Thus tail order (`TailLE`) bounds call spreads and calls. For laws of equal mass, it also
bounds moments and reverses the put order.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

lemma Ici_antitone : Antitone (fun t ↦ a.μ.real (Ici t)) :=
  fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)
lemma Ioi_le_Ici (t) : a.μ.real (Ioi t) ≤ a.μ.real (Ici t) :=
  measureReal_mono Ioi_subset_Ici_self
lemma Ici_le_Ioi (h : s < t) : a.μ.real (Ici t) ≤ a.μ.real (Ioi s) :=
  measureReal_mono (Ici_subset_Ioi.mpr h)

lemma Iic_eq (t) : a.μ.real (Iic t) = a.mass - a.μ.real (Ioi t) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi]; rfl
lemma Iio_eq (t) : a.μ.real (Iio t) = a.mass - a.μ.real (Ici t) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici]; rfl

lemma Ici_reflect (t) : a.reflect.μ.real (Ici t) = a.mass - a.μ.real (Ioi (-t)) := by
  rw [μ_reflect, Measure.real, Measure.map_apply measurable_neg measurableSet_Ici, ← Iic_eq]
  simp [Measure.real]
lemma Ioi_reflect (t) : a.reflect.μ.real (Ioi t) = a.mass - a.μ.real (Ici (-t)) := by
  rw [μ_reflect, Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, ← Iio_eq]
  simp [Measure.real]

lemma Ici_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) := by
  refine (ENNReal.tendsto_toReal (measure_ne_top a.μ _)).comp
    (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ a.μ
      (As := Ici) (fun _ ↦ measurableSet_Ici) fun x ↦ ?_)
  rcases lt_or_ge x t with hx | hx
  · filter_upwards [Ioo_mem_nhdsLT hx] with s hs
    exact iff_of_false hs.1.not_ge hx.not_ge
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_true ((mem_Iio.mp hs).le.trans hx) hx

lemma Ioi_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (a.Ici_left t)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)
    (.of_forall a.Ioi_le_Ici)

lemma Ioi_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) := by
  refine (ENNReal.tendsto_toReal (measure_ne_top a.μ _)).comp
    (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ a.μ
      (As := Ioi) (fun _ ↦ measurableSet_Ioi) fun x ↦ ?_)
  rcases le_or_gt x t with hx | hx
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_false (hx.trans (mem_Ioi.mp hs).le).not_gt hx.not_gt
  · filter_upwards [Ioo_mem_nhdsGT hx] with s hs
    exact iff_of_true hs.2 hx

lemma Ici_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.Ioi_right t) tendsto_const_nhds
    (.of_forall a.Ioi_le_Ici)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)

lemma call_secant_right (t) :
    Tendsto (fun s ↦ (a.call t - a.call s) / (s - t)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.Ici_right t) tendsto_const_nhds
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (a.call_secant hs).1)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (a.call_secant hs).2)

lemma Ici_atTop : Tendsto (fun s ↦ a.μ.real (Ici s)) atTop (𝓝 0) := by
  rw [← ENNReal.toReal_zero, ← measure_empty (μ := a.μ)]
  refine (ENNReal.tendsto_toReal (measure_ne_top a.μ _)).comp
    (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ a.μ
      (As := Ici) (fun _ ↦ measurableSet_Ici) fun x ↦ ?_)
  filter_upwards [eventually_gt_atTop x] with s hs
  exact iff_of_false hs.not_ge (notMem_empty x)

lemma Ioi_atBot : Tendsto (fun s ↦ a.μ.real (Ioi s)) atBot (𝓝 a.mass) := by
  have h := (tendsto_const_nhds (x := a.mass)).sub (a.reflect.Ici_atTop.comp tendsto_neg_atBot_atTop)
  simpa only [Function.comp_def, Ici_reflect, neg_neg, sub_sub_cancel, sub_zero] using h

lemma Ici_atBot : Tendsto (fun s ↦ a.μ.real (Ici s)) atBot (𝓝 a.mass) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le a.Ioi_atBot tendsto_const_nhds
    a.Ioi_le_Ici (fun _ ↦ a.measureReal_le_mass _)

variable {a b}

lemma TailLE.Ioi (h : a.TailLE b) (t) : a.μ.real (Ioi t) ≤ b.μ.real (Ioi t) :=
  le_of_tendsto_of_tendsto' (a.Ici_right t) (b.Ici_right t) h
lemma tailLE_iff_Ioi : a.TailLE b ↔ ∀ t, a.μ.real (Ioi t) ≤ b.μ.real (Ioi t) :=
  ⟨TailLE.Ioi, fun h t ↦ le_of_tendsto_of_tendsto' (a.Ioi_left t) (b.Ioi_left t) h⟩

lemma tailLE_of_lt
    (h : ∀ s t, s < t → a.μ.real (Ioi t) ≤ b.μ.real (Ici s)) : a.TailLE b := by
  intro t
  apply ge_of_tendsto (b.Ici_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨u, hu, hu'⟩ := exists_between (show s < t from hs)
  exact (a.Ici_le_Ioi hu').trans (h s u hu)

/-- Open tail order makes the difference of the two calls nonincreasing. -/
lemma TailLE.call_sub (h : a.TailLE b) (hst : s ≤ t) :
    a.call s - a.call t ≤ b.call s - b.call t := by
  suffices b.call t - a.call t ≤ b.call s - a.call s by linarith
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun x ↦ b.call x - a.call x) (B := fun _ ↦ b.call s - a.call s) (B' := fun _ ↦ 0)
    (b.call_continuous.sub a.call_continuous).continuousOn le_rfl continuousOn_const
    (fun x _ ↦ (hasDerivAt_const x _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hst)
  intro x _ r hr
  have lim := (a.call_secant_right x).sub (b.call_secant_right x)
  apply Eventually.frequently
  filter_upwards [lim.eventually (gt_mem_nhds ((sub_nonpos.mpr (h.Ioi x)).trans_lt hr))] with z hz
  rw [slope_def_field, show b.call z - a.call z - (b.call x - a.call x) =
    a.call x - a.call z - (b.call x - b.call z) by ring, sub_div]
  exact hz

/-- Let the upper strike of a call spread go to infinity. -/
lemma TailLE.callLE (h : a.TailLE b) : a.CallLE b := fun s ↦ by
  have ha := a.call_tail.const_sub (a.call s)
  have hb := b.call_tail.const_sub (b.call s)
  rw [sub_zero] at ha hb
  refine le_of_tendsto_of_tendsto ha hb ?_
  filter_upwards [eventually_ge_atTop s] with t hst
  exact h.call_sub hst

lemma TailLE.reflect (h : a.TailLE b) (hm : a.mass = b.mass) :
    b.reflect.TailLE a.reflect := by
  intro t; rw [Ici_reflect, Ici_reflect, hm]; exact sub_le_sub_left (h.Ioi _) _

lemma TailLE.putLE (h : a.TailLE b) (hm : a.mass = b.mass) : b.PutLE a := by
  simpa using (h.reflect hm).callLE.reflect

lemma TailLE.moment (h : a.TailLE b) (hm : a.mass = b.mass) : a.moment ≤ b.moment :=
  h.callLE.moment hm

lemma TailLE.eq (h : a.TailLE b) (hm : a.mass = b.mass)
    (hM : a.moment = b.moment) : a = b :=
  h.callLE.antisymm ((callLE_iff_putLE hm.symm hM.symm).mpr (h.putLE hm))

lemma TailLE.rfl : a.TailLE a := fun _ ↦ le_rfl
lemma TailLE.antisymm (h : a.TailLE b) (k : b.TailLE a) : a = b :=
  h.callLE.antisymm k.callLE

end OAI.NumberTheory.BSD.RADCOM.SLaw
