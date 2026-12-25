/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Tail
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI

/-!
# Uniform energy tails

`UI2` handles square-tightness along filters. For convergent families this is
equivalent to convergence of second moments. Sums, scalings and dilations are
bounded directly on tails. Also second moment lower semicontinuity and square
integrability at limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
namespace SLaw
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal NNReal

variable {a b : SLaw} {r s t : ℝ} {ι : Type*} {l : Filter ι} {f g : ι → SLaw}

lemma _root_.Filter.Tendsto.slFee (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i => (f i).fee t) l (𝓝 (a.fee t)) :=
  (h.slCall _).add (h.slPut _)

lemma continuous_head (r) : Continuous (fun a : SLaw => a.head r) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => a.fee 0 + 1)
  · exact .of_forall fun b => b.fee_continuous.aestronglyMeasurable
  · filter_upwards [(tendsto_id.slFee 0).eventually
      (ge_mem_nhds (show a.fee 0 < a.fee 0 + 1 by linarith))] with b hb
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (b.fee_nonneg _)]
    exact (b.fee_antitone ht.1.le).trans hb
  · exact integrableOn_const (by simp)
  · exact .of_forall fun t => tendsto_id.slFee t

lemma _root_.Filter.Tendsto.slHead (h : Tendsto f l (𝓝 a)) (r) :
    Tendsto (fun i => (f i).head r) l (𝓝 (a.head r)) :=
  (continuous_head r).continuousAt.tendsto.comp h

lemma lower_moment2 : LowerSemicontinuous moment2 := by
  intro a c hc
  have h : c / 2 < a.moment2 / 2 := (ENNReal.div_lt_div_iff_left
    (by simp) (by simp)).mpr hc
  obtain ⟨r, hr⟩ := (a.tendsto_ofReal_head.eventually (lt_mem_nhds h)).exists
  filter_upwards [(ENNReal.tendsto_ofReal (tendsto_id.slHead (a := a) r)).eventually
    (lt_mem_nhds hr)] with b hb
  exact lt_of_not_ge (fun hle => (b.ofReal_head_le r).trans
    (ENNReal.div_le_div_right hle _) |>.not_gt hb)

lemma moment2_le_of_tendsto [l.NeBot] (h : Tendsto f l (𝓝 a))
    {c : ι → ℝ≥0∞} {C} (hc : Tendsto c l (𝓝 C)) (he : ∀ᶠ i in l, (f i).moment2 ≤ c i) :
    a.moment2 ≤ C := by
  by_contra! hlt
  obtain ⟨x, hx, hx'⟩ := exists_between hlt
  obtain ⟨i, hi, hi', hi''⟩ := (he.and ((h.eventually (lower_moment2 a x hx')).and
    (hc.eventually (gt_mem_nhds hx)))).exists
  exact hi.not_gt (lt_trans hi'' hi')

lemma square_of_tendsto [l.NeBot] (h : Tendsto f l (𝓝 a))
    {c : ι → ℝ} {C} (hc : Tendsto c l (𝓝 C))
    (he : ∀ᶠ i in l, (f i).Square ∧ (f i).ms ≤ c i) :
    a.Square ∧ a.ms ≤ C := by
  have hC : 0 ≤ C := ge_of_tendsto hc (he.mono fun i hi => (f i).ms_nonneg.trans hi.2)
  have hi : a.moment2 ≤ ENNReal.ofReal C := moment2_le_of_tendsto h
    (ENNReal.tendsto_ofReal hc) (he.mono fun i hi => by
      rw [← ofReal_ms hi.1]
      exact ENNReal.ofReal_le_ofReal hi.2)
  exact ⟨square_iff.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi), by
    simpa [hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hi⟩

lemma fee_le_tailReal (ha : a.Square) (h : r ≤ s) :
    (s-r) * a.fee s ≤ a.tailReal r := calc
  _ = ∫ _ in Ioc r s, a.fee s := by simp [h]
  _ ≤ ∫ t in Ioc r s, a.fee t := setIntegral_mono_on
    (integrableOn_const (by simp)) a.fee_continuous.integrableOn_Ioc
      measurableSet_Ioc fun _ ht => a.fee_antitone ht.2
  _ ≤ _ := setIntegral_mono_set (ha.int_fee r) (.of_forall fun t => a.fee_nonneg t)
    (Eventually.of_forall Ioc_subset_Ioi_self)

lemma tail_add (a b : SLaw) (r : ℝ) : (a + b).tail r = a.tail r + b.tail r := by
  have h (t) : (a + b).fee t = a.fee t + b.fee t := by
    simp only [fee, call_add, put_add, add_add_add_comm]
  simp only [tail_def, h, ENNReal.ofReal_add (a.fee_nonneg _) (b.fee_nonneg _)]
  exact lintegral_add_left (by have := a.fee_continuous; fun_prop) _

lemma tail_smul (c : ℝ≥0) (a : SLaw) (r : ℝ) : (c • a).tail r = c * a.tail r := by
  simp only [tail_def, fee, call_smul, put_smul, ← mul_add]
  simp_rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact lintegral_const_mul' _ _ ENNReal.coe_ne_top

lemma tail_dilate_le (a : SLaw) {c : ℝ} {C : ℝ≥0} (hc : |c| ≤ C) (hr : 0 ≤ r) :
    (a.dilate c).tail (C * r) ≤ ↑(C ^ 2) * a.tail r := by
  rw [tail_eq _ (by positivity), tail_eq _ hr, μ_dilate, lintegral_map (by fun_prop) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), NNReal.coe_pow,
    ← mul_div_assoc, ← mul_pow, mul_max_of_nonneg _ _ C.coe_nonneg, mul_zero, mul_sub, abs_mul]
  gcongr

namespace UI2

lemma mass (h : UI2 f l) : ∃ C, ∀ᶠ i in l, (f i).mass ≤ C := h.1

lemma square (h : UI2 f l) : ∀ᶠ i in l, (f i).Square := by
  obtain ⟨r, -, hr⟩ := h.2 1 one_pos
  exact hr.mono fun i hi => tail_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi)

lemma tails (h : UI2 f l) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ≥ 0, ∀ᶠ i in l, (f i).tailReal r ≤ ε := by
  obtain ⟨r, hr0, hr⟩ := h.2 ε hε
  exact ⟨r, hr0, hr.mono fun i hi => by
    simpa [hε.le, toReal_tail] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hi⟩

lemma tails_eventually (h : UI2 f l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ i in l, (f i).tailReal r ≤ ε := by
  obtain ⟨s, -, hs⟩ := h.tails hε
  filter_upwards [eventually_ge_atTop s] with r hr
  filter_upwards [h.square, hs] with i hi hi'
  exact (hi.tailReal_antitone hr).trans hi'

lemma mk (hm : ∃ M, ∀ᶠ i in l, (f i).mass ≤ M)
    (hs : ∀ᶠ i in l, (f i).Square)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ r ≥ 0, ∀ᶠ i in l, (f i).tailReal r ≤ ε) :
    UI2 f l := by
  refine ⟨hm, fun ε hε => ?_⟩
  obtain ⟨r, hr0, hr⟩ := ht ε hε
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hs, hr] with i hi hi'
  rw [← hi.ofReal_tailReal r]
  exact ENNReal.ofReal_le_ofReal hi'

lemma ui (h : UI2 f l) : UI f l := by
  refine ⟨h.mass, fun ε hε => ?_⟩
  obtain ⟨r, -, hr⟩ := h.tails hε
  use r + 1
  filter_upwards [h.square, hr] with i hi hi'
  have hf := (fee_le_tailReal hi (show r ≤ r+1 by linarith)).trans hi'
  rw [add_sub_cancel_left, one_mul] at hf
  exact ⟨(le_add_of_nonneg_right ((f i).put_nonneg _)).trans hf,
    (le_add_of_nonneg_left ((f i).call_nonneg _)).trans hf⟩

lemma ms (h : UI2 f l) : ∃ C, ∀ᶠ i in l, (f i).ms ≤ C := by
  obtain ⟨M, hM⟩ := h.ui.dev 0
  obtain ⟨r, hr0, hr⟩ := h.tails one_pos
  use 2*(r*M+1)
  filter_upwards [h.square, hr, hM] with i hi hi' hi''
  have := ((f i).head_le_dev hr0).trans (mul_le_mul_of_nonneg_left hi'' hr0)
  linarith [hi.head_add_tailReal hr0]

lemma square_limit [l.NeBot] (h : UI2 f l) (ht : Tendsto f l (𝓝 a)) : a.Square := by
  obtain ⟨C, hC⟩ := h.ms
  exact (square_of_tendsto ht tendsto_const_nhds (h.square.and hC)).1

lemma tendsto_ms (h : UI2 f l) (ht : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => (f i).ms) l (𝓝 a.ms) := by
  rcases eq_or_ne l ⊥ with rfl | hn
  · exact tendsto_bot
  have : l.NeBot := ⟨hn⟩
  have ha := h.square_limit ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨r, hr0, hr, hr'⟩ := ((eventually_ge_atTop 0).and
    ((h.tails_eventually hε').and (ha.tendsto_tailReal.eventually (gt_mem_nhds hε')))).exists
  filter_upwards [h.square, hr, Metric.tendsto_nhds.mp (ht.slHead r) _ hε'] with i hi hi' hi''
  rw [Real.dist_eq, abs_lt] at hi'' ⊢
  constructor <;> linarith [hi.head_add_tailReal hr0, ha.head_add_tailReal hr0,
    a.tailReal_nonneg r, (f i).tailReal_nonneg r]

lemma of_tendsto_le (ht : Tendsto f l (𝓝 a)) (ha : a.Square)
    (hs : ∀ᶠ i in l, (f i).Square)
    (hm : ∀ c, a.ms < c → ∀ᶠ i in l, (f i).ms ≤ c) :
    UI2 f l := by
  refine mk (UI.of_tendsto ht).mass hs (fun ε hε => ?_)
  obtain ⟨r, hr0, hr⟩ := ((eventually_ge_atTop 0).and (ha.tendsto_tailReal.eventually
    (gt_mem_nhds (by positivity : 0 < ε/4)))).exists
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hs, hm (a.ms+ε) (by linarith), (ht.slHead r).eventually
    (lt_mem_nhds (by linarith : a.head r - ε/4 < a.head r))] with i hi hi' hi''
  linarith [hi.head_add_tailReal hr0, ha.head_add_tailReal hr0]

lemma of_tendsto (ht : Tendsto f l (𝓝 a))
    (hs : ∀ᶠ i in l, (f i).Square)
    (hm : Tendsto (fun i => (f i).ms) l (𝓝 a.ms)) :
    UI2 f l := by
  rcases eq_or_ne l ⊥ with rfl | hn
  · simp [UI2]
    exact fun _ _ => ⟨0, le_rfl⟩
  have : l.NeBot := ⟨hn⟩
  exact of_tendsto_le ht (square_of_tendsto ht hm (hs.mono fun _ hi => ⟨hi, le_rfl⟩)).1
    hs (fun _ hc => hm.eventually (ge_mem_nhds hc))

lemma iff_tendsto (ht : Tendsto f l (𝓝 a)) (hs : ∀ᶠ i in l, (f i).Square) :
    UI2 f l ↔ Tendsto (fun i => (f i).ms) l (𝓝 a.ms) :=
  ⟨fun h => h.tendsto_ms ht, of_tendsto ht hs⟩

lemma of_dom (h : UI2 g l) (he : ∀ᶠ i in l, (f i).CallLE (g i) ∧ (f i).PutLE (g i)) :
    UI2 f l := by
  refine ⟨(h.ui.of_dom he).mass, fun ε hε => ?_⟩
  obtain ⟨r, hr0, hr⟩ := h.2 ε hε
  refine ⟨r, hr0, ?_⟩
  filter_upwards [he, hr] with i hi hi'
  exact (tail_mono_fee (fun t _ => add_le_add (hi.1 t) (hi.2 (-t)))).trans hi'

lemma add (hf : UI2 f l) (hg : UI2 g l) : UI2 (fun i => f i + g i) l := by
  obtain ⟨M, hM⟩ := hf.mass
  obtain ⟨N, hN⟩ := hg.mass
  refine ⟨⟨M + N, (hM.and hN).mono fun i hi => (mass_add ..).trans_le (add_le_add hi.1 hi.2)⟩,
    fun ε hε => ?_⟩
  obtain ⟨r, hr0, hr⟩ := hf.2 _ (half_pos hε)
  obtain ⟨s, -, hs⟩ := hg.2 _ (half_pos hε)
  refine ⟨max r s, hr0.trans (le_max_left ..), (hr.and hs).mono fun i hi => ?_⟩
  rw [tail_add, ← add_halves ε, ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]
  exact add_le_add (((f i).tail_antitone (le_max_left ..)).trans hi.1)
    (((g i).tail_antitone (le_max_right ..)).trans hi.2)

/-- Tails controlled by a fixed multiple of tight tails, at a rescaled cutoff. -/
private lemma of_tail_le (h : UI2 f l) (hm : ∃ M, ∀ᶠ i in l, (g i).mass ≤ M) (K c : ℝ≥0)
    (ht : ∀ᶠ i in l, ∀ r ≥ 0, (g i).tail (c * r) ≤ K * (f i).tail r) : UI2 g l := by
  refine ⟨hm, fun ε hε => ?_⟩
  obtain ⟨r, hr0, hr⟩ := h.2 (ε / (K + 1)) (by positivity)
  refine ⟨c * r, by positivity, (ht.and hr).mono fun i hi => (hi.1 r hr0).trans ?_⟩
  refine (mul_le_mul_right hi.2 _).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg, mul_div_left_comm]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right hε.le (div_le_one_of_le₀ (by simp) (by positivity)))

variable {x : ι → ℝ} {C : ℝ}

lemma scale (hf : UI2 f l) (h : ∀ᶠ i in l, x i ≤ C) :
    UI2 (fun i => (f i).scale (x i)) l := by
  obtain ⟨M, hM⟩ := hf.mass
  refine hf.of_tail_le ⟨C.toNNReal * M, ?_⟩ C.toNNReal 1 ?_
  · filter_upwards [h, hM] with i hi hm
    rw [SLaw.scale, mass_smul]
    exact mul_le_mul (Real.toNNReal_mono hi) hm (f i).mass_nonneg (NNReal.coe_nonneg _)
  · filter_upwards [h] with i hi r _
    rw [SLaw.scale, tail_smul, NNReal.coe_one, one_mul]
    gcongr

lemma dilate (hf : UI2 f l) (h : ∀ᶠ i in l, |x i| ≤ C) :
    UI2 (fun i => (f i).dilate (x i)) l :=
  hf.of_tail_le (by simpa only [mass_dilate] using hf.mass) (C.toNNReal ^ 2) C.toNNReal
    (h.mono fun i hi _ hr => (f i).tail_dilate_le (hi.trans (Real.le_coe_toNNReal C)) hr)

end UI2
end SLaw

end OAI.NumberTheory.BSD.RADCOM
