/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Bose.Echo
public import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth

/-!
# From Bose prices to Gaussian width

Compare scores −1 and −2 on a flat. Difference reads off width
from dyadic growth, and also equals integral of clipped support
against homogeneous momentum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose

open Chip Momentum MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Classical
open OAI.NumberTheory.Transcendence.TensorRate

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open DiagonalPrice

variable {o : E} {s : Finset E}

-- Translate the chosen site to zero. The support is then nonnegative
-- and translation preserves the width of the configuration.
private def ridge (ho : o ∈ s) : E → ℝ :=
  support _ ((show s.Nonempty from ⟨o, ho⟩).image (-o + ·))

private lemma ridge_nn (ho : o ∈ s) (k : E) : 0 ≤ ridge ho k := by
  have h0 : 0 ∈ s.image (-o + ·) := Finset.mem_image.mpr ⟨o, ho, neg_add_cancel o⟩
  unfold ridge support
  simpa using Finset.le_sup' (fun x : E => ⟪k, x⟫) h0

private def cap (x : ℝ) : ℝ := max (x - 1) 0 - max (x - 2) 0

private lemma cap_small (x : ℝ) : |cap x| ≤ 1 := by
  rw [cap,abs_le]
  constructor <;> grind

private lemma cap_nonneg (x : ℝ) : 0 ≤ cap x :=
  sub_nonneg.mpr (max_le_max (by linarith) le_rfl)

private def row0 (o : E) : Pair E := ⟨o, 0⟩

private def probes (s : Finset E) (a : ℝ) : Finset (Pair E) := s.image (fun x => ⟨x, -a⟩)

private lemma probes_gain (ho : o ∈ s) (a : ℝ) (k : E) :
    gain (row0 o) (probes s a) k = max (ridge ho k - a) 0 := by
  apply eq_of_forall_ge_iff
  intro r
  rw [gain_le_iff, max_le_iff, and_comm, sub_le_iff_le_add, ridge, support, Finset.sup'_le_iff]
  simp [row0, probes, neg_add_eq_sub, real_inner_comm k, ← sub_eq_add_neg]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma probes_good (o : E) (s : Finset E) {a : ℝ} (ha : 0 < a) :
    Good (row0 o) (probes s a) := by simp [Good,row0,probes,ha]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Set

private lemma ridge_tail (ho : o ∈ s) {a : ℝ} (ha : 0 < a) :
    Λ E {k | a < ridge ho k} = ENNReal.ofReal (width s / a) := by
  have hcont : Continuous (ridge ho) := by
    unfold ridge support
    fun_prop
  have hm := measurableSet_lt (measurable_const (a := a)) hcont.measurable
  have hn : {k | a < ridge ho k} ⊆ {(0:E)}ᶜ := by
    rintro k hk (e : k = 0)
    subst k
    have hzero : ridge ho 0 = 0 := by simp [ridge, support]
    exact ha.not_gt ((show a < ridge ho 0 from hk).trans_eq hzero)
  rw [Λ,Measure.restrict_apply hm,Set.inter_eq_self_of_subset_left hn,
    Measure.map_apply (by fun_prop) hm,
    Measure.prod_apply (hm.preimage (by fun_prop))]
  have eq : width s / a = ∫ k, scaleInv a * ridge ho k ∂stdGaussian E := by
    have hs : s.Nonempty := ⟨o, ho⟩
    rw [← width_translate s (-o), width_eq (hs.image (-o + ·)),
      integral_const_mul, ridge]
    unfold scaleInv
    ring
  have hi : Integrable (ridge ho) (stdGaussian E) := integrable_support _ _
  rw [eq, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
    (.of_forall fun k => mul_nonneg (scaleInv_pos ha).le (ridge_nn ho _))]
  apply lintegral_congr_ae
  refine .of_forall (fun k => ?_)
  beta_reduce
  rw [Measure.restrict_apply ((hm.preimage (by fun_prop)).preimage (by fun_prop))]

  have interval : volume (Ioo (0:ℝ) (scaleInv a * ridge ho k)) = _ :=
    (Real.volume_Ioo).trans (congrArg ENNReal.ofReal (sub_zero _))
  rw [← interval]
  congr 1
  ext r
  change (a < ridge ho (scaleInv r • k) ∧ 0 < r) ↔ 0 < r ∧ r < scaleInv a * ridge ho k
  rw [and_comm]
  refine and_congr_right fun hr => ?_
  rw [ridge, support_smul_direction _ _ k (scaleInv_pos hr).le]
  unfold scaleInv
  field_simp

private lemma integral_cap (ho : o ∈ s)
    (hi : Integrable (fun k => cap (ridge ho k)) (Λ E)) :
    (∫ k, cap (ridge ho k) ∂Λ E) = width s * Real.log 2 := by
  have hg := width_nonneg s
  rw [hi.integral_eq_integral_meas_lt (.of_forall fun _ => cap_nonneg _),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self) ?_]
  · trans ∫ x in Ioo (0:ℝ) 1, width s * (1/(1+x))
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have e : {k | x < cap (ridge ho k)} = {k | 1+x < ridge ho k} := by
        obtain ⟨a,b⟩ := hx
        ext k
        simp only [mem_ofPred_eq,cap]
        grind
      have hp : 0 < 1+x := add_pos zero_lt_one hx.1
      simp only [measureReal_def,e,ridge_tail ho hp,ENNReal.toReal_ofReal (div_nonneg hg hp.le)]
      ring

    · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_left (fun x : ℝ => 1/x) 1,
        integral_one_div]
      · norm_num
      · norm_num [uIcc]
  · intro x hx
    have hx' : 1 ≤ x := le_of_not_gt (fun h => hx.2 ⟨hx.1,h⟩)
    have e : {k | x < cap (ridge ho k)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ => not_lt.mpr (((le_abs_self _).trans (cap_small _)).trans hx')
    rw [e]; simp

variable {ι : Type*} {K S : Type} [Field K]

lemma Air.width_of_doubling (hd : Doubling S K) (A : Air ι E K S)
    (s : Finset E) (hs : s.Nonempty) :
    Tendsto (fun i => A.width i (s.image (A.site i))) A.u
      (𝓝 (Transcendence.TensorRate.width s)) := by
  obtain ⟨o,ho⟩ := hs
  let w i := A.width i (s.image (A.site i))
  let f a i T := thermal (A.price i) (A.site i) T (row0 o) (probes s a)
  have hf a (ha : 0 < a) : A.Echo (f a) w (fun k => max (ridge ho k - a) 0) := by
    have he : sites (row0 o) (probes s a) = s := by
      simp [sites,row0,probes,Finset.image_image,Function.comp_def,ho]
    simpa only [w,he,show gain (row0 o) (probes s a) = _ from funext (probes_gain ho a)]
      using A.echo hd (probes_good o s ha)

  have hh : A.Echo (f 1 - f 2) (w-w) (fun k => cap (ridge ho k)) :=
    (hf _ zero_lt_one).sub (hf _ zero_lt_two)
  have hb := fun k => cap_small (ridge ho k)
  have hi := (hh.defect_bound hb 1 zero_lt_one).1
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  suffices h : Tendsto (fun i => w i * Real.log 2) A.u
      (𝓝 (Transcendence.TensorRate.width s * Real.log 2)) by
    simpa only [mul_div_cancel_right₀ _ hl] using h.div_const (Real.log 2)
  obtain ⟨c,hc⟩ := (hf _ zero_lt_two).doubles
  rw [← integral_cap ho hi]
  apply hh.pin ⟨_,hb⟩ c
  intro T hT
  refine .of_forall fun i => ?_
  have e : f 1 i T = f 2 i (2*T) := by
    have e : (-1:ℝ)/T = (-2)/(2*T) := by field_simp
    simp [f,thermal,probes,row0,Finset.image_image,Function.comp_def,billPair,e]
  change |f 1 i T - _ - _| ≤ _
  rw [e]
  exact hc i T hT
