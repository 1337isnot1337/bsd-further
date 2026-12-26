/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Open and closed upper tails, stochastic comparison

The difference of two calls is the integral of the tail masses between their strikes.
So tail order (`TailLE`) bounds calls and total mass. For laws of equal mass, it also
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
  have hI : (⋂ s : Iio t, Ici (s : ℝ)) = Ici t := by
    ext x
    simp only [mem_iInter, mem_Ici, Subtype.forall, mem_Iio]
    refine ⟨fun hx ↦ le_of_not_gt fun hxt ↦ ?_, fun hx s hs ↦ hs.le.trans hx⟩
    obtain ⟨s, hxs, hst⟩ := exists_between hxt
    exact hxs.not_ge (hx s hst)
  have h := (ENNReal.tendsto_toReal (measure_ne_top a.μ _)).comp
    (tendsto_measure_iInter_atTop (μ := a.μ) (s := fun s : Iio t ↦ Ici (s : ℝ))
      (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h ↦ Ici_subset_Ici.mpr h)
      ⟨⟨t - 1, sub_one_lt t⟩, measure_ne_top _ _⟩)
  rw [hI] at h
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact hc.trans_le (a.Ici_antitone (le_of_lt hs))
  · obtain ⟨⟨u, hu⟩, huc⟩ := (h.eventually (gt_mem_nhds hc)).exists
    filter_upwards [Ioo_mem_nhdsLT hu] with s hs
    exact (a.Ici_antitone hs.1.le).trans_lt huc

lemma Ioi_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (a.Ici_left t)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)
    (.of_forall a.Ioi_le_Ici)

lemma Ioi_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) := by
  have hneg : Tendsto Neg.neg (𝓝[>] t) (𝓝[<] (-t)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs; exact neg_lt_neg (mem_Ioi.mp hs)⟩
  have h := (tendsto_const_nhds (x := a.mass)).sub ((a.reflect.Ici_left (-t)).comp hneg)
  simpa only [Function.comp_def, Ici_reflect, neg_neg, sub_sub_cancel] using h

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
  have hI : (⋂ s : ℝ, Ici s) = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦
      (lt_add_one x).not_ge (mem_iInter.mp hx (x + 1))
  have h := (ENNReal.tendsto_toReal (measure_ne_top a.μ _)).comp
    (tendsto_measure_iInter_atTop (μ := a.μ) (s := Ici)
      (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h ↦ Ici_subset_Ici.mpr h) ⟨0, measure_ne_top _ _⟩)
  simpa only [hI, measure_empty, ENNReal.toReal_zero, Function.comp_def, Measure.real] using h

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

/-- The price of a call spread is the integral of the tail masses between its strikes. -/
lemma ofReal_call_sub (a : SLaw) (hst : s ≤ t) :
    ENNReal.ofReal (a.call s - a.call t) =
      ∫⁻ r in Ioi 0, if s + r < t then a.μ (Ioi (s + r)) else 0 := by
  have hn (x : ℝ) : 0 ≤ max (x - s) 0 - max (x - t) 0 :=
    sub_nonneg.mpr (max_le_max (sub_le_sub_left hst x) le_rfl)
  have hi : Integrable (fun x ↦ max (x - s) 0 - max (x - t) 0) a.μ :=
    (a.call_int s).sub (a.call_int t)
  rw [call, call, ← integral_sub (a.call_int _) (a.call_int _),
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),
    lintegral_eq_lintegral_meas_lt _ (.of_forall hn) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr' : 0 < r := hr
  -- For `0 < r < t - s`, the spread payoff exceeds `r` exactly when `x > s + r`.
  -- For `r ≥ t - s`, it never exceeds `r`.
  split_ifs with h
  · congr 1
    ext x
    simp only [mem_ofPred_eq, mem_Ioi]
    grind
  · convert measure_empty (μ := a.μ)
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    grind

lemma TailLE.call_sub (h : a.TailLE b) (hst : s ≤ t) :
    a.call s - a.call t ≤ b.call s - b.call t := by
  rw [← ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (b.call_antitone hst)),
    a.ofReal_call_sub hst, b.ofReal_call_sub hst]
  refine lintegral_mono fun r ↦ ?_
  dsimp only
  split_ifs
  · exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (h.Ioi _)
  · exact le_rfl

/-- Let the upper strike of a call spread go to infinity. -/
lemma TailLE.callLE (h : a.TailLE b) : a.CallLE b := fun s ↦ by
  have ha := a.call_tail.const_sub (a.call s)
  have hb := b.call_tail.const_sub (b.call s)
  rw [sub_zero] at ha hb
  refine le_of_tendsto_of_tendsto ha hb ?_
  filter_upwards [eventually_ge_atTop s] with t hst
  exact h.call_sub hst

lemma TailLE.mass (h : a.TailLE b) : a.mass ≤ b.mass := h.callLE.mass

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

lemma tailLE_iff_call_sub : a.TailLE b ↔
    ∀ s t, s ≤ t → a.call s - a.call t ≤ b.call s - b.call t := by
  refine ⟨fun h _ _ ↦ h.call_sub, fun h t ↦ ?_⟩
  apply le_of_tendsto_of_tendsto (a.call_secant_left t) (b.call_secant_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_le_div_of_nonneg_right (h _ _ (le_of_lt hs)) (sub_nonneg.mpr (le_of_lt hs))

lemma TailLE.mul_left (h : a.TailLE b) (c : SLaw) : (c * a).TailLE (c * b) := by
  rw [tailLE_iff_call_sub]
  intro s t hst
  rw [call_mul, call_mul, call_mul, call_mul,
    ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..),
    ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..)]
  exact integral_mono ((c.call_mul_int ..).sub (c.call_mul_int ..))
    ((c.call_mul_int ..).sub (c.call_mul_int ..))
    (fun _ ↦ h.call_sub (sub_le_sub_right hst _))

lemma TailLE.mul_right (h : a.TailLE b) (c : SLaw) : (a * c).TailLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left c

end OAI.NumberTheory.BSD.RADCOM.SLaw
