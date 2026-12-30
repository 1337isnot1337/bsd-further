/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import OAI.NumberTheory.BSD.RADCOM.WeakLimit.Portmanteau

/-!
# Continuous tests with uniformly bounded second moment

Convenient weak convergence upgrade for a fixed real continuous function f:
if the second moments are uniformly bounded, then so is that of the limit,
and the first moments converge.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.WeakLimit

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
variable {ι : Type*}

/-- A continuous function with uniformly bounded second moments. -/
structure SqBound (l : Filter ι) (μ : ι → Measure α) (f : α → ℝ) : Prop where
  cont : Continuous f
  bound
    : ∃ C,
      ∀ᶠ i in l,
        Integrable (fun x => f x ^ 2) (μ i) ∧ ∫ x, f x ^ 2 ∂(μ i) ≤ C

variable {l : Filter ι} {μ : ι → Measure α} {ν : Measure α} {f g : α → ℝ}

namespace SqBound

lemma zero (l : Filter ι) (μ : ι → Measure α) : SqBound l μ (fun _ => 0) :=
  ⟨continuous_const, 0, by simp⟩

lemma const (h : WeakLimit l μ ν) (c : ℝ) : SqBound l μ (fun _ => c) := by
  obtain ⟨C,hC⟩ := exists_gt (ν.real univ * c ^ 2)
  refine ⟨continuous_const, C, ?_⟩
  filter_upwards [h.eventually_finite, ((h.real .univ).mul_const _).eventually_le_const hC]
    with i _ hi
  exact ⟨integrable_const _, by simpa [integral_const]⟩

lemma const_mul (hf : SqBound l μ f) (c : ℝ) : SqBound l μ (fun x => c * f x) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨continuous_const.mul hf.cont, c^2 * C, ?_⟩
  filter_upwards [hC] with i hi
  simp only [mul_pow, integral_const_mul]
  exact ⟨hi.1.const_mul _, mul_le_mul_of_nonneg_left hi.2 (sq_nonneg _)⟩

lemma mono_measure (hf : SqBound l μ f) {ρ : ι → Measure α}
    (h : ∀ᶠ i in l, ρ i ≤ μ i) : SqBound l ρ f := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hf.cont, C, ?_⟩
  filter_upwards [hC,h] with i hi le
  exact ⟨hi.1.mono_measure le, (integral_mono_measure le (Eventually.of_forall fun x => sq_nonneg _) hi.1).trans hi.2⟩

lemma smul_measure (hf : SqBound l μ f) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    SqBound l (fun i => c • μ i) f := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hf.cont, c.toReal * C, ?_⟩
  filter_upwards [hC] with i hi
  rw [integral_smul_measure]
  exact ⟨hi.1.smul_measure hc, mul_le_mul_of_nonneg_left hi.2 ENNReal.toReal_nonneg⟩

lemma comp (hf : SqBound l μ f) {β : Type*} [TopologicalSpace β] [MeasurableSpace β]
    {k : β → α} {ρ : ι → Measure β} (hk : Continuous k)
    (h : ∀ᶠ i in l, MeasurePreserving k (ρ i) (μ i)) :
    SqBound l ρ (fun x => f (k x)) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hf.cont.comp hk, C, ?_⟩
  filter_upwards [hC, h] with i hi hki
  refine ⟨hki.integrable_comp_of_integrable hi.1, ?_⟩
  rw [← hki.map_eq] at hi
  rw [← integral_map hki.measurable.aemeasurable hi.1.aestronglyMeasurable]
  exact hi.2

-- For R > 0, f² / R bounds both the error from clipping f to [-R, R]
-- and the indicator of the set where f² ≥ R.
private lemma exists_integral_sq_div_le (hf : SqBound l μ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in l,
      Integrable (fun x => f x ^ 2 / R) (μ i) ∧ ∫ x, f x ^ 2 / R ∂(μ i) ≤ ε := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨R, hR, hlt⟩ := exists_pos_lt_mul hε C
  refine ⟨R, hR, ?_⟩
  filter_upwards [hC] with i hi
  rw [integral_div]
  exact ⟨hi.1.div_const R, (div_le_iff₀' hR).mpr (hi.2.trans hlt.le)⟩

variable [OpensMeasurableSpace α]

private lemma addAux (hf : SqBound l μ f) (hg : SqBound l μ g)
    {k : α → ℝ} (hk : Continuous k)
    (h : ∀ᶠ i in l, ∀ᵐ x ∂(μ i), k x ^ 2 ≤ f x ^ 2 + g x ^ 2) : SqBound l μ k := by
  obtain ⟨C,hC⟩ := hf.bound
  obtain ⟨D,hD⟩ := hg.bound
  refine ⟨hk, C + D, ?_⟩
  filter_upwards [hC,hD,h] with i hi hj hki
  have ik : Integrable (fun x => k x ^ 2) (μ i) :=
    (hi.1.add hj.1).mono' (hk.pow 2).aestronglyMeasurable
      (hki.mono fun x hx => by simpa)
  refine ⟨ik, (integral_mono_ae ik (hi.1.add hj.1) hki).trans ?_⟩
  rw [integral_add' hi.1 hj.1]
  exact add_le_add hi.2 hj.2

lemma mono (hf : SqBound l μ f) (hg : Continuous g)
    (h : ∀ᶠ i in l, ∀ᵐ x ∂(μ i), |g x| ≤ |f x|) : SqBound l μ g := by
  apply hf.addAux (zero _ _) hg
  simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, sq_le_sq] using h

lemma add (hf : SqBound l μ f) (hg : SqBound l μ g) :
    SqBound l μ (fun x => f x + g x) := by
  refine (hf.const_mul 2).addAux (hg.const_mul 2) (hf.cont.add hg.cont)
    (Eventually.of_forall fun _ => Eventually.of_forall fun x => ?_)
  nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x + g x)]

lemma sub (hf : SqBound l μ f) (hg : SqBound l μ g) :
    SqBound l μ (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

lemma sum {J : Type*} {s : Finset J} {k : J → α → ℝ} (h : ∀ j ∈ s, SqBound l μ (k j)) :
    SqBound l μ (fun x => ∑ j ∈ s, k j x) := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction k (SqBound l μ) (fun _ _ => add) (zero l μ) h

lemma mul (hf : SqBound l μ (fun x => f x ^ 2)) (hg : SqBound l μ (fun x => g x ^ 2))
    (cf : Continuous f) (cg : Continuous g) : SqBound l μ (fun x => f x * g x) := by
  refine hf.addAux hg (cf.mul cg) (Eventually.of_forall fun _ => Eventually.of_forall fun x => ?_)
  nlinarith [sq_nonneg (f x ^ 2 - g x ^ 2), sq_nonneg (f x * g x)]

lemma of_sq (hf : SqBound l μ (fun x => f x ^ 2)) (cf : Continuous f)
    (h : WeakLimit l μ ν) : SqBound l μ f := by
  simpa using hf.mul (g := fun _ => 1) (const h _) cf continuous_const

end SqBound
variable [OpensMeasurableSpace α]

lemma integral_le_of_nonneg [l.NeBot] (h : WeakLimit l μ ν)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) {C : ℝ}
    (hb : ∀ᶠ i in l, Integrable f (μ i) ∧ ∫ x, f x ∂(μ i) ≤ C) :
    Integrable f ν ∧ ∫ x, f x ∂ν ≤ C := by
  have := h.finite
  -- On each sublevel set the bounded continuous test min f n agrees with f.
  let s (n : ℕ) := {x | f x ≤ n}
  have cover : AECover ν atTop s :=
    ⟨.of_forall fun x => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x)),
      fun _ => measurableSet_le hf.measurable measurable_const⟩
  have localBound (n : ℕ) : IntegrableOn f (s n) ν ∧ ∫ x in s n, f x ∂ν ≤ C := by
    let k (x : α) := min (f x) (n : ℝ)
    have kc : Continuous k := hf.min continuous_const
    have kn (x) : 0 ≤ k x := le_min (hn x) (Nat.cast_nonneg _)
    have kb (x) : |k x| ≤ n := (abs_of_nonneg (kn x)).trans_le (min_le_right _ _)
    have ki : Integrable k ν := .of_bound kc.aestronglyMeasurable n (.of_forall kb)
    have eq : EqOn k f (s n) := fun _ hx => min_eq_left hx
    refine ⟨ki.integrableOn.congr_fun eq (cover.measurableSet n), ?_⟩
    rw [← setIntegral_congr_fun (cover.measurableSet n) eq]
    refine (setIntegral_le_integral ki (.of_forall kn)).trans ?_
    refine le_of_tendsto (h.integral kc kb) ?_
    filter_upwards [hb] with i hi
    exact (integral_mono_of_nonneg (.of_forall kn) hi.1
      (.of_forall fun _ => min_le_left ..)).trans hi.2
  have bound := Eventually.of_forall (f := atTop) fun n => (localBound n).2
  have hi := cover.integrable_of_integral_bounded_of_nonneg_ae C
    (fun n => (localBound n).1) (.of_forall hn) bound
  exact ⟨hi, le_of_tendsto (cover.integral_tendsto_of_countably_generated hi) bound⟩

lemma SqBound.limit_memLp [l.NeBot] (hf : SqBound l μ f)
    (h : WeakLimit l μ ν) : MemLp f 2 ν := by
  obtain ⟨_,hb⟩ := hf.bound
  exact (memLp_two_iff_integrable_sq hf.cont.aestronglyMeasurable).mpr
    (h.integral_le_of_nonneg (hf.cont.pow 2) (fun _ => sq_nonneg _) hb).1

lemma SqBound.tendsto (hf : SqBound l μ f) (h : WeakLimit l μ ν) :
    Tendsto (fun i => ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  have := h.finite
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R, hR, bound⟩ := hf.exists_integral_sq_div_le (by positivity : 0 < ε / 3)
  have limitBound := h.integral_le_of_nonneg ((hf.cont.pow 2).div_const R)
    (fun _ => div_nonneg (sq_nonneg _) hR.le) bound
  -- Clip to the test interval. Only the excess over R contributes to the error.
  let k (x) := max (-R) (min (f x) R)
  have kc : Continuous k := continuous_const.max (hf.cont.min continuous_const)
  have kb (x) : |k x| ≤ R := by
    rw [abs_le]
    exact ⟨le_max_left .., max_le (neg_le_self hR.le) (min_le_right ..)⟩
  have ke (x) : ‖k x - f x‖ ≤ f x ^ 2 / R := by
    rw [norm_sub_rev]
    have err : |f x - k x| = max (|f x| - R) 0 := by
      unfold k
      simp only [abs_eq_max_neg]
      grind
    rw [Real.norm_eq_abs, err, le_div_iff₀ hR, max_mul_of_nonneg _ _ hR.le, zero_mul]
    exact max_le (by nlinarith [sq_nonneg (|f x| - R), sq_abs (f x)]) (sq_nonneg _)
  have error (ρ : Measure α) [IsFiniteMeasure ρ]
      (hr : Integrable (fun x => f x ^ 2 / R) ρ ∧ ∫ x, f x ^ 2 / R ∂ρ ≤ ε / 3) :
      dist (∫ x, k x ∂ρ) (∫ x, f x ∂ρ) ≤ ε / 3 := by
    have ik : Integrable k ρ := .of_bound kc.aestronglyMeasurable R (.of_forall kb)
    have fi := integrable_of_norm_sub_le hf.cont.aestronglyMeasurable ik hr.1 (.of_forall ke)
    rw [dist_eq_norm, ← integral_sub ik fi]
    exact (norm_integral_le_of_norm_le hr.1 (.of_forall ke)).trans hr.2
  filter_upwards [h.eventually_finite, bound,
    Metric.tendsto_nhds.mp (h.integral kc kb) (ε / 3) (by positivity)] with i _ hi eb
  calc
    _ ≤ _ := dist_triangle4 _ (∫ x, k x ∂(μ i)) (∫ x, k x ∂ν) _
    _ < ε / 3 + ε / 3 + ε / 3 := by
      rw [dist_comm (∫ x, f x ∂(μ i))]
      exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (error _ hi) eb) (error _ limitBound)
    _ = ε := by ring

omit [OpensMeasurableSpace α] in
lemma SqBound.exists [PolishSpace α] [BorelSpace α] {u : Ultrafilter ι} {c : ℝ≥0}
    (hf : SqBound u μ f)
    (hm : ∀ᶠ i in u, μ i univ ≤ c)
    (hk : ∀ b : ℝ, ∃ K : Set α, IsCompact K ∧
      ∀ᶠ i in u, ∀ᵐ x ∂(μ i), f x ^ 2 ≤ b → x ∈ K) :
    ∃ ν, WeakLimit u μ ν := by
  refine exists_of_tight hm (fun _ hε => ?_)
  obtain ⟨e, _, he, he'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨b, hb, bound⟩ := hf.exists_integral_sq_div_le (ENNReal.ofReal_pos.mp he)
  obtain ⟨K, hK, h⟩ := hk b
  refine ⟨K, hK, ?_⟩
  filter_upwards [bound, h] with i hr hk
  -- Outside K, the normalized square is at least one almost everywhere.
  have tail : Kᶜ ≤ᵐ[μ i] {x | b ≤ f x ^ 2} :=
    hk.mono fun _ hx hmem => le_of_not_ge fun hlt => hmem (hx hlt)
  calc
    μ i Kᶜ ≤ μ i {x | b ≤ f x ^ 2} := measure_mono_ae tail
    _ ≤ ENNReal.ofReal (∫ x, f x ^ 2 / b ∂(μ i)) :=
      hr.1.measure_le_integral (.of_forall fun _ => div_nonneg (sq_nonneg _) hb.le)
        (fun _ hx => (one_le_div₀ hb).mpr hx)
    _ ≤ _ := (ENNReal.ofReal_le_ofReal hr.2).trans he'.le

end OAI.NumberTheory.BSD.RADCOM.WeakLimit
