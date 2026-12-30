/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Present
public import OAI.NumberTheory.HeckeWeil.AR.Ramp
public import OAI.NumberTheory.HeckeWeil.AR.Layers
public import OAI.NumberTheory.HeckeWeil.AR.Ind

/-!
# Cut calculus

Cuts in any flag presentation agree with the intrinsic zoom,
by sandwiching a two-sided clip between indicators using level comparisons.

Thus get lattice formulas and distributional properties via the intrinsic results.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [Flags X]

private lemma clip_lower (x : X) : ind (cut x 1) ≤ clip x 0 1 := by
  rw [clip_eq_inf _ zero_le_one, anchor_zero]
  refine le_inf (le_iff_cut.mpr fun t => ?_) (ind_le_one _)
  rw [cut_ind]
  split_ifs with h h'
  · exact (anchor_le_iff.mp ((anchor_nonpos h).trans le_sup_right)).ge
  · exact (antitone_cut x h').trans (cut_mono le_sup_left _)
  · exact bot_le

private lemma clip_upper (x : X) : clip x 0 1 ≤ ind (cut x 0) := by
  rw [clip, anchor_zero]
  refine sup_le (le_iff_cut.mpr fun t => ?_) (ind_nonneg _)
  rw [cut_ind]
  split_ifs with h h'
  · exact le_top
  · exact (cut_mono inf_le_left _).trans (antitone_cut x (not_le.mp h).le)
  · exact (le_anchor_iff.mp inf_le_right _ (not_le.mp h')).le

private lemma sandwich (x : X) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ind (cut x t) ≤ ramp x t r ∧ ramp x t r ≤ ind (cut x (t - r⁻¹)) := by
  let y := shift (dil r x) (1 - r * t)
  have e (s : ℝ) : cut y s = cut x (t + (s - 1) * r⁻¹) := by
    rw [cut_shift, cut_dil hr]
    congr 1
    field_simp
    ring
  change ind (cut x t) ≤ clip y 0 1 ∧ clip y 0 1 ≤ _
  constructor
  · simpa [e] using clip_lower y
  · simpa [e, sub_eq_add_neg] using clip_upper y

/-- A ramp differs from the sharp cut by at most the mass in its transition interval. -/
lemma d1_ind_ramp_le (x : X) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    d1 (ind (cut x t) : X) (ramp x t r) ≤ len (cut x (t - r⁻¹)) - len (cut x t) := by
  obtain ⟨lo, hi⟩ := sandwich x t hr
  rw [d1_of_le lo, len_ind]
  exact sub_le_sub ((len_mono hi).trans_eq (len_ind _)) le_rfl

lemma isInd_ind (U : Obj X) : IsInd (ind U) :=
  ⟨ind_nonneg U, ind_le_one U, (size_sq_ind U).trans (len_ind U).symm⟩

private lemma gap_ind (U V : Obj X) : gap (ind U) (ind V) = gap U V := by
  rw [gap_eq, ← ind_inf, len_ind, len_ind, gap_eq]

lemma dist_sq_ind (U V : Obj X) : dist (ind U) (ind V) ^ 2 = dist U V := by
  rw [(isInd_ind U).dist_sq (isInd_ind V), d1, gap_ind, gap_ind, dist_eq_d1, d1]

@[fun_prop]
lemma continuous_ind : Continuous (ind : Obj X → X) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have e (y : Obj X) : dist (ind y) (ind x) = √(dist y x) := by
    rw [← dist_sq_ind, Real.sqrt_sq dist_nonneg]
  simp only [e]
  simpa using
    ((show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).dist (tendsto_const_nhds (x := x))).sqrt

private lemma inv_lim (t : ℝ) : Tendsto (fun r => t - r⁻¹) atTop (𝓝[≤] t) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_inv_atTop_zero.const_sub t,
    (eventually_ge_atTop 0).mono fun _ h => sub_le_self _ (inv_nonneg.mpr h)⟩

private lemma agrees (x : X) (t : ℝ) : breakPoint x t = ind (cut x t) := by
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto (tendsto_ramp ..)
      ((continuous_ind.tendsto _).comp ((cut_left x t).tendsto.comp (inv_lim t)))
    exact (eventually_gt_atTop 0).mono fun _ h => (sandwich x t h).2
  · exact ge_of_tendsto (tendsto_ramp ..)
      ((eventually_gt_atTop 0).mono fun _ h => (sandwich x t h).1)

/-- Joint continuity at continuity cuts. Upper bound on distance to base cut via
gaps of two ramps, continuous_ind at finite zoom; upper bound at base point tends to zero. -/
lemma continuousAt_cut {x : X} {t : ℝ} (h : ContinuousAt (cut x) t) :
    ContinuousAt (fun p : X × ℝ => cut p.1 p.2) (x, t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let k := ind (cut x t)
  let g (r : ℝ) (p : X × ℝ) := gap (ramp p.1 p.2 r) k + gap k (ramp p.1 (p.2 + r⁻¹) r)
  have upper (p : X × ℝ) (r : ℝ) (hr : 0 < r) :
      dist (cut p.1 p.2) (cut x t) ≤ g r p := by
    rw [dist_eq_d1, d1, ← gap_ind, ← gap_ind (cut x t)]
    have b := (sandwich p.1 (p.2 + r⁻¹) hr).2
    rw [add_sub_cancel_right] at b
    exact add_le_add (gap_mono_left (sandwich _ _ hr).1 _) (gap_anti_right _ b)
  have cont (r : ℝ) : Continuous (g r) := by unfold g ramp; fun_prop
  have hlim : Tendsto (fun r => gap (cut x (t - r⁻¹)) (cut x t) +
      gap (cut x t) (cut x (t + r⁻¹))) atTop (𝓝 0) := by
    have hl : Tendsto (fun r => t + r⁻¹) atTop (𝓝 t) := by
      simpa using tendsto_inv_atTop_zero.const_add t
    simpa [Function.comp_def] using
      (((cut_left x t).tendsto.comp (inv_lim t)).gap (tendsto_const_nhds (x := cut x t))).add
        ((tendsto_const_nhds (x := cut x t)).gap (h.tendsto.comp hl))
  obtain ⟨r, hr, he⟩ := ((eventually_gt_atTop 0).and (hlim.eventually_lt_const he)).exists
  rw [← gap_ind, ← gap_ind (cut x t)] at he
  have hh : g r (x, t) < ε :=
    lt_of_le_of_lt (add_le_add (gap_mono_left (sandwich _ _ hr).2 _)
      (gap_anti_right _ (sandwich _ _ hr).1)) he
  exact (((cont r).tendsto _).eventually_lt_const hh).mono fun p => lt_of_le_of_lt (upper p r hr)

lemma countable_cut (x : X) : {t | ¬ ContinuousAt (cut x) t}.Countable := by
  apply ((len_mono.comp_antitone (antitone_cut x)).countable_not_continuousAt).mono
  intro t ht h
  apply ht
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have g (s : ℝ) : dist (cut x s) (cut x t) = |len (cut x s) - len (cut x t)| := by
    rcases le_total s t with k | k
    · rw [dist_comm, dist_rank_of_le (antitone_cut x k), abs_of_nonneg
        (sub_nonneg.mpr (len_mono (antitone_cut x k)))]
    · rw [dist_rank_of_le (antitone_cut x k), abs_sub_comm, abs_of_nonneg
        (sub_nonneg.mpr (len_mono (antitone_cut x k)))]
  simp only [g]
  simpa [Function.comp_def] using (h.tendsto.sub_const (len (cut x t))).abs

lemma cut_inf (x y : X) (t : ℝ) : cut (x ⊓ y) t = cut x t ⊓ cut y t :=
  ind_inj.mp (by rw [ind_inf, ← agrees, break_inf, agrees, agrees])

lemma cut_sup (x y : X) (t : ℝ) : cut (x ⊔ y) t = cut x t ⊔ cut y t :=
  ind_inj.mp (by rw [ind_sup, ← agrees, break_sup, agrees, agrees])

lemma tail_displ (x : X) (t : ℝ) : (displ 0 x).real (Ici t) = len (cut x t) := by
  rw [← break_len, agrees, len_ind]

lemma integrable_tail (x : X) : Integrable (tailLen (cut x)) := by
  have h : tailLen (cut x) = Layers.tail (displ 0 x) := by
    ext
    rw [tailLen, total_obj, Layers.tail, tail_displ, displ_mass]
  rw [h]
  exact (Layers.tail_mean (displ_int ..)).1

private lemma gap_tail (x y : X) (t : ℝ) :
    gap (cut x t) (cut y t) = tailLen (cut x) t - tailLen (cut (x ⊓ y)) t := by
  rw [gap_eq, tailLen, tailLen, cut_inf]
  ring

lemma integrable_gap_cut (x y : X) : Integrable (fun t => gap (cut x t) (cut y t)) := by
  simp only [gap_tail]
  exact (integrable_tail x).sub (integrable_tail _)

lemma integral_gap_cut (x y : X) : (∫ t, gap (cut x t) (cut y t)) = gap x y := by
  simp only [gap_tail]
  rw [integral_sub (integrable_tail _) (integrable_tail _), ← len_eq_cut, ← len_eq_cut, gap_eq]

lemma tendsto_cut_top (x : X) : Tendsto (cut x) atTop (𝓝 ⊥) := by
  have e : (⋂ t : ℝ, Ici t) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun t h => by
      obtain ⟨s, hs⟩ := exists_gt t
      exact hs.not_ge (mem_iInter.mp h s)
  have k := tendsto_measure_iInter_atTop (μ := displ 0 x) (s := Ici)
    (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ => Ici_subset_Ici.mpr) ⟨0, measure_ne_top _ _⟩
  rw [e, measure_empty] at k
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_bot, ← tail_displ, Measure.real]
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp k

lemma tendsto_cut_bot (x : X) : Tendsto (cut x) atBot (𝓝 ⊤) := by
  have k := tendsto_measure_iUnion_atBot (μ := displ 0 x) (s := Ici)
    (fun _ _ => Ici_subset_Ici.mpr)
  rw [iUnion_Ici] at k
  have h : Tendsto (fun t => (displ 0 x).real (Ici t)) atBot (𝓝 ((displ 0 x).real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp k
  simp only [tail_displ, displ_mass] at h
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_top, total_obj, sub_self] using h.const_sub (rate X)

lemma isFil_bounded {L : Type*} [RankLat L] (f : ℝ → L) (ha : Antitone f)
    (hl : ∀ t, ContinuousWithinAt f (Iic t) t)
    (l u : ℝ) (h₁ : ∀ t ≤ l, f t = ⊤) (h₂ : ∀ t, u < t → f t = ⊥) :
    IsFil f := by
  refine ⟨ha, hl, ?_⟩
  have m : Measurable (tailLen f) :=
    (len_mono.comp_antitone ha).measurable.sub
      (.ite measurableSet_Iic measurable_const measurable_const)
  let s := Ioc (min 0 l) (max 0 u)
  have i : Integrable (s.indicator (fun t => (1 + |t|) * total L)) :=
    Continuous.integrableOn_Ioc (by fun_prop) |>.integrable_indicator measurableSet_Ioc
  apply i.mono' (by fun_prop)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 1 + |t| by positivity)]
  by_cases lo : t ≤ min 0 l
  · rw [indicator_of_notMem (show t ∉ s from fun h => lo.not_gt h.1),
      tailLen, h₁ _ (le_min_iff.mp lo).2, len_top, ite_eq_left (le_min_iff.mp lo).1]
    simp
  by_cases hi : max 0 u < t
  · rw [indicator_of_notMem (show t ∉ s from fun h => hi.not_ge h.2),
      tailLen, h₂ _ (max_lt_iff.mp hi).2, len_bot, ite_eq_right (max_lt_iff.mp hi).1.not_ge]
    simp
  rw [indicator_of_mem (show t ∈ s from ⟨not_le.mp lo, not_lt.mp hi⟩)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [tailLen, abs_le]
  split <;> constructor <;> linarith [len_nonneg (f t), len_le_total (f t)]

lemma measurable_cut (x : X) : StronglyMeasurable (cut x) :=
  .of_countable_not_continuousAt (countable_cut x)

lemma cut_clip (x : X) (a b t : ℝ) :
    cut (clip x a b) t = if t ≤ a then ⊤ else if t ≤ b then cut x t else ⊥ := by
  rw [clip, cut_sup, cut_inf, cut_anchor, cut_anchor]
  split_ifs <;> simp

lemma pair_ind (U V : Obj X) : pair (ind U) (ind V) = len (U ⊓ V) := by
  rw [(isInd_ind U).pair_len (isInd_ind V), ← ind_inf, len_ind]

lemma ind_cut_one {x : X} (hx : IsInd x) : ind (cut x 1) = x := by rw [← agrees, hx.break_one]

lemma integrable_dist_cut (x y : X) : Integrable (fun t => dist (cut x t) (cut y t)) := by
  simp only [dist_eq_d1, d1]
  exact (integrable_gap_cut x y).add (integrable_gap_cut y x)

lemma integral_dist_cut (x y : X) : (∫ t, dist (cut x t) (cut y t)) = d1 x y := by
  simp only [dist_eq_d1, d1]
  rw [integral_add (integrable_gap_cut ..) (integrable_gap_cut ..), integral_gap_cut,
    integral_gap_cut]

/-- Indicator recovery via left zoom, useful for naturality of cuts. -/
lemma tendsto_clip_cut (x : X) (t : ℝ) :
    Tendsto (fun r : ℝ => clip (shift (dil r x) (1 - r * t)) 0 1) atTop (𝓝 (ind (cut x t))) := by
  rw [← agrees]; exact tendsto_ramp x t

-- Keep lattice lemmas manual to avoid overlaps.
attribute [simp] len_ind size_sq_ind

end OAI.NumberTheory.HeckeWeil.AR
