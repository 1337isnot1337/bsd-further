/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.GaussLaw
public import OAI.NumberTheory.HeckeWeil.AR.ScoreProof
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Mills

/-!
# Pairing with an indicator

A top cut attains the call bound. In particular in probability
units, against a centered Gaussian the pairing is bounded above by
standard deviation times the standard-normal density (at z with
tail equal to the indicator proportion).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open AR MeasureTheory ProbabilityTheory M.Gauss Set

variable {X : Type*} [Flags X] {x : X}

section

lemma ind_pair_call (x : X) (u : Obj X) (t : ℝ) :
    pair (ind u) x ≤ call 0 x t + t * len u ∧
    (u = cut x t → pair (ind u) x = call 0 x t + t * len u) := by
  obtain ⟨S, h, hx, hu⟩ := exists_maxFlat_pair x (ind u)
  obtain ⟨μ, sc⟩ := h.scores
  have := sc.finite
  have hj := h.shift_mem hx (-t)
  have hi := sc.integral_mul hu hj
  have law : μ.map (fun ω => ω x) = displ 0 x := by simpa using sc.map_eval hx
  rw [one_mul, pair_shift_right, len_ind, neg_mul, ← sub_eq_add_neg] at hi
  rw [← sub_le_iff_le_add, ← sub_eq_iff_eq_add, ← hi, ← displ_call, ← law,
    strike, integral_map (measurable_pi_apply x).aemeasurable (by fun_prop)]
  -- The indicator can select at most the positive part, and the upper cut selects it exactly.
  constructor
  · refine integral_mono_ae (sc.integrable_mul hu hj)
      (((sc.integrable hx).sub (integrable_const t)).sup (integrable_const 0)) ?_
    filter_upwards [sc.ae_shift hx (-t), sc.ae_ind hu] with ω e hb
    rw [e, ← sub_eq_add_neg]
    rcases hb with e | e <;> simp [e]
  · rintro rfl
    apply integral_congr_ae
    filter_upwards [sc.ae_shift hx (-t), sc.ae_ind hu, sc.seen_cut hx t] with ω e hb he
    have : ω (ind (cut x t)) = 1 ↔ t ≤ ω x := iff_of_eq he
    rw [e]
    grind

end

lemma gauss_std (s : ℝ) :
    gauss s = (gaussianReal 0 1).map (s * ·) := by
  simpa [gauss] using (gauss_scale 1 s).symm

lemma Normal.call_add (h : Normal x) (hp : 0 < size x) (z : ℝ) :
    call 0 x (z * size x) + z * size x * tail z = dens z * size x := by
  rw [normal_iff.mp h, gauss_std, strike_scale hp, mul_div_cancel_right₀ _ hp.ne',
    ← excess_rec0, excess_eq z 1 one_ne_zero]
  simp only [pow_one, strike]
  ring

lemma Normal.len_cut (h : Normal x) (hp : 0 < size x) (z : ℝ) :
    len (cut x (z * size x)) = tail z := by
  rw [← tail_displ, h.displ_eq, gauss_std, map_measureReal_apply (by fun_prop) measurableSet_Ici]
  unfold tail
  congr 1
  ext y
  simp [hp, hp.ne']

lemma Normal.ind_pair_le (h : Normal x) (hp : 0 < size x)
    {u : Obj X} {z : ℝ} (hu : len u = tail z) :
    pair (ind u) x ≤ dens z * size x :=
  (ind_pair_call x u (z * size x)).1.trans_eq (by rw [hu, h.call_add hp])

lemma Normal.cut_pair (h : Normal x) (hp : 0 < size x) (z : ℝ) :
    pair (ind (cut x (z * size x))) x = dens z * size x :=
  ((ind_pair_call ..).2 rfl).trans (by rw [h.len_cut hp, h.call_add hp])

lemma continuous_tail_probability {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (fun t => μ.real (Ici t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨a, ha⟩ := exists_lt t
  simpa using ((integrableOn_const (C := (1 : ℝ)) (s := Ici a)
    (μ := μ) (hs := measure_ne_top _ _)).continuousOn_Ici_primitive_Ici.continuousAt
      (Ici_mem_nhds ha))

lemma Normal.continuous_cut (h : Normal x) (hp : 0 < size x) :
    Continuous (cut x) := by
  have : NullSingletonClass (gauss (size x)) :=
    nullSingletonClass_gaussianReal (by positivity)
  have hc : Continuous (fun t => len (cut x t)) := by
    simp only [← tail_displ, h.displ_eq]
    exact continuous_tail_probability
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have ht := (hc.tendsto t).dist tendsto_const_nhds (b := len (cut x t))
  rw [dist_self] at ht
  refine ht.congr (fun s => ?_)
  rw [Real.dist_eq]
  rcases le_total t s with hts | hst
  · rw [abs_sub_comm, ← dist_rank_of_le (antitone_cut x hts), abs_of_nonneg dist_nonneg]
  · rw [← dist_rank_of_le (antitone_cut x hst), abs_of_nonneg dist_nonneg, dist_comm]

end OAI.NumberTheory.HeckeWeil.G
