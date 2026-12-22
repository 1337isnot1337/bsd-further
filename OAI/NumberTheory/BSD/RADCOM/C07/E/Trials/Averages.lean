/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Clock

/-!
# Bounded RVs and block averaging

* `RV`: measurable and in a compact, for easy integration.
* Block averages of a sequence bounded uniformly with constant off-diagonal
  integrals of inner products (finite measure, proper inner product space) converge almost everywhere.
-/

@[expose] public section
open MeasureTheory Filter Set Topology Finset
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Trials

variable
  {Ω' : Type*} [MeasurableSpace Ω']
  {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]

@[fun_prop]
structure RV (f : Ω' → X) : Prop where
  meas : Measurable f
  compact : ∃ K : Set X, IsCompact K ∧ ∀ ω, f ω ∈ K

@[fun_prop]
lemma RV.const (x : X) : RV (fun _ : Ω' => x) :=
  ⟨measurable_const, {x}, isCompact_singleton, fun _ => mem_singleton _⟩

@[fun_prop]
lemma RV.pair {f : Ω' → X} {g : Ω' → Y} (hf : RV f) (hg : RV g) :
    RV (fun ω => (f ω, g ω)) := by
  refine ⟨hf.meas.prodMk hg.meas, ?_⟩
  obtain ⟨s,h,c⟩ := hf.compact
  obtain ⟨t,k,d⟩ := hg.compact
  exact ⟨_, h.prod k, fun ω => ⟨c ω, d ω⟩⟩

@[fun_prop]
lemma RV.comp [OpensMeasurableSpace X] [BorelSpace Y]
    {f : Ω' → X} {g : X → Y} (hf : RV f) (hg : Continuous g) : RV (fun ω => g (f ω)) := by
  refine ⟨hg.measurable.comp hf.meas, ?_⟩
  obtain ⟨s,h,c⟩ := hf.compact
  exact ⟨_, h.image hg, fun ω => mem_image_of_mem _ (c ω)⟩

@[fun_prop]
lemma RV.indicator [Zero X] {f : Ω' → X} (hf : RV f) {s} (hs : MeasurableSet s) :
    RV (fun ω => s.indicator f ω) := by
  refine ⟨hf.meas.indicator hs, ?_⟩
  obtain ⟨t,h,c⟩ := hf.compact
  refine ⟨insert 0 t, h.insert _, fun ω => ?_⟩
  by_cases m : ω ∈ s <;> simp [m, c]

variable {E : Type*} [NormedAddCommGroup E]

section
variable [MeasurableSpace E]

lemma RV.bound {f : Ω' → E} (hf : RV f) : ∃ C, ∀ ω, ‖f ω‖ ≤ C := by
  obtain ⟨s,h,p⟩ := hf.compact
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn continuousOn_id
  exact ⟨C, fun ω => hC _ (p ω)⟩

variable [BorelSpace E] [SecondCountableTopology E]

lemma RV.int {μ : Measure Ω'} [IsFiniteMeasure μ] {f : Ω' → E} (hf : RV f) :
    Integrable f μ :=
  let ⟨C,hC⟩ := hf.bound
  .of_bound hf.meas.aestronglyMeasurable C (Eventually.of_forall hC)

@[fun_prop]
lemma RV.sum {ι : Type*} (s : Finset ι) {f : ι → Ω' → E} (hf : ∀ i, RV (f i)) :
    RV (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (RV.const (Ω' := Ω') (0 : E))
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact ((hf i).pair ih).comp (g := fun p => p.1 + p.2) (by fun_prop)

end

noncomputable section

def block (n : ℕ) := Finset.Ico (4 ^ n) (2 * 4 ^ n)

@[simp] lemma card_block (n) : #(block n) = 4^n := by simp [block]; omega

section
variable [NormedSpace ℝ E]

def av (n : ℕ) (f : ℕ → E) : E := ((4 : ℝ) ^ n)⁻¹ • ∑ i ∈ block n, f i

variable (n : ℕ)

lemma av_const (x : E) : av n (fun _ => x) = x := by
  unfold av
  rw [sum_const, card_block, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow,
    Nat.cast_ofNat, inv_smul_smul₀ (by positivity)]

lemma av_congr {f g : ℕ → E} (h : ∀ i ∈ block n, f i = g i) : av n f = av n g := by
  unfold av; rw [sum_congr rfl h]

lemma av_mono {f g : ℕ → ℝ} (h : ∀ i ∈ block n, f i ≤ g i) : av n f ≤ av n g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

lemma av_le {f : ℕ → ℝ} {c} (h : ∀ i ∈ block n, f i ≤ c) : av n f ≤ c :=
  (av_mono n h).trans_eq (av_const ..)

lemma norm_av_le {f : ℕ → E} {c} (h : ∀ i ∈ block n, ‖f i‖ ≤ c) : ‖av n f‖ ≤ c := by
  apply le_trans _ (av_le n h)
  rw [av, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)

lemma av_add (f g : ℕ → E) :
    av n (fun i => f i + g i) = av n f + av n g := by
  simp [av, sum_add_distrib]

lemma av_sub (f g : ℕ → E) :
    av n (fun i => f i - g i) = av n f - av n g := by
  simp [av, sum_sub_distrib, smul_sub]

lemma av_mul (a : ℝ) (f) :
    av n (fun i => a * f i) = a * av n f := by
  simp [av, ← mul_sum, mul_left_comm]

lemma integral_av {μ : Measure Ω'} [CompleteSpace E]
    {f : ℕ → Ω' → E} (h : ∀ i, Integrable (f i) μ) :
    ∫ ω, av n (fun i => f i ω) ∂μ = av n (fun i => ∫ ω, f i ω ∂μ) := by
  unfold av; rw [integral_smul, integral_finsetSum _ (fun i _ => h i)]

@[fun_prop] lemma RV.av [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℕ → Ω' → E} (hf : ∀ i, RV (f i)) :
    RV (fun ω => av n (fun i => f i ω)) :=
  (RV.sum _ hf).comp (g := fun e => ((4 : ℝ)^n)⁻¹ • e) (by fun_prop)

lemma block_escapes {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ n in atTop, ∀ i ∈ block n, p i := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<4)).eventually
    (eventually_ge_atTop a)] with n hn i hi
  exact ha i (hn.trans (Finset.mem_Ico.mp hi).1)

lemma tendsto_av {f : ℕ → E} {x} (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => av n f) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds] at *
  intro ε hε
  filter_upwards [block_escapes (h _ (half_pos hε))] with n hn
  rw [dist_eq_norm, ← av_const n x, ← av_sub]
  exact (norm_av_le n (fun i hi => by simpa [dist_eq_norm] using (hn i hi).le)).trans_lt
    (half_lt_self hε)
end

variable [InnerProductSpace ℝ E]

lemma av_inner (n) (f) (y : E) :
    ⟪av n f, y⟫ = av n (fun i => ⟪f i, y⟫) := by
  simp [av, real_inner_smul_left, sum_inner]

lemma inner_av (n) (x : E) (f) :
    ⟪x, av n f⟫ = av n (fun i => ⟪x, f i⟫) := by
  simp [av, real_inner_smul_right, inner_sum]

variable
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure Ω'} [IsFiniteMeasure μ]

omit [InnerProductSpace ℝ E] in
private lemma ae_sum {f : ℕ → Ω' → E} (hf : ∀ n, RV (f n)) {C : ℝ}
    (h : ∀ n, ∫ ω, ‖f n ω‖ ^2 ∂μ ≤ C * ((4 : ℝ)^n)⁻¹) :
    ∀ᵐ ω ∂μ, Summable (fun n => ‖f n ω‖) := by
  have hs : Summable fun n : ℕ => √C * (1 / 2 : ℝ) ^ n := summable_geometric_two.mul_left _
  refine summable_norm_of_tsum_eLpNorm_ne_top one_le_two
    (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_))
  obtain ⟨K, hK⟩ := (hf n).bound
  rw [(MemLp.of_bound (hf n).meas.aestronglyMeasurable K (.of_forall hK)
    ).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [← one_div, ← Real.sqrt_eq_rpow]
  refine (Real.sqrt_le_sqrt (h n)).trans_eq ?_
  rw [Real.sqrt_mul' _ (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm,
    ← inv_pow, Real.sqrt_sq (by positivity), one_div, inv_pow]

structure ArrayLaw (μ : Measure Ω') (f : ℕ → Ω' → E) (c : ℝ) : Prop where
  rv (i) : RV (f i)
  bounded : ∃ C : ℝ, ∀ i ω, ‖f i ω‖ ≤ C
  cross (i j) (h : i ≠ j) : ∫ ω, ⟪f i ω, f j ω⟫ ∂μ = c

namespace ArrayLaw

variable {f : ℕ → Ω' → E} {c : ℝ} (h : ArrayLaw μ f c)
include h

private lemma av_cross (m n) :
    ∫ ω, ⟪av m (fun i => f i ω), av n (fun j => f j ω)⟫ ∂μ =
      av m (fun i => av n (fun j => ∫ ω, ⟪f i ω, f j ω⟫ ∂μ)) := by
  have fr := h.rv
  simp_rw [av_inner, inner_av]
  rw [integral_av]
  · exact av_congr m (fun i _ => integral_av n fun j => RV.int (by fun_prop))
  · exact fun i => RV.int (by fun_prop)

private lemma consecutive (n) :
    ∫ ω, ⟪av n (fun i => f i ω), av (n+1) (fun i => f i ω)⟫ ∂μ = c := by
  rw [h.av_cross]
  refine Eq.trans ?_ (av_const n c)
  refine av_congr n fun i hi => ?_
  exact (av_congr _ (fun j hj => h.cross i j (by
    rw [block, pow_succ] at hj
    exact ((Finset.mem_Ico.mp hi).2.trans_le ((by omega : 2*4^n ≤ 4^n*4).trans
      (Finset.mem_Ico.mp hj).1)).ne))).trans (av_const ..)

private lemma second :
    ∃ K : ℝ, ∀ n, ∫ ω, ‖av n (fun i => f i ω)‖^2 ∂μ ≤ c + K * ((4 : ℝ)^n)⁻¹ := by
  obtain ⟨C,b⟩ := h.bounded
  let K := μ.real Set.univ * C^2 - c
  refine ⟨K, fun n => ?_⟩
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [h.av_cross]
  apply av_le
  intro i hi
  calc
    _ ≤ av n (fun j => c + if i = j then K else 0) := by
      apply av_mono
      intro j _
      split
      · subst j
        have fr := h.rv
        calc
          _ ≤ ∫ _ : Ω', C^2 ∂μ := by
            refine integral_mono (RV.int (by fun_prop)) (integrable_const _) (fun ω => ?_)
            rw [real_inner_self_eq_norm_sq]
            exact pow_le_pow_left₀ (by positivity) (b i ω) _
          _ = c + K := by rw [integral_const, smul_eq_mul]; unfold K; ring
      · rename_i ne; rw [h.cross i j ne, add_zero]
    _ = _ := by rw [av_add, av_const]; simp [av,hi,mul_comm]

private lemma differences :
    ∀ᵐ ω ∂μ, Summable (fun n => dist (av n (fun i => f i ω)) (av (n+1) (fun i => f i ω))) := by
  obtain ⟨K,b⟩ := h.second
  have fr := h.rv
  simp_rw [dist_eq_norm]
  refine ae_sum (C := K*(1+1/4)) (fun n => by fun_prop) (fun n => ?_)
  simp_rw [norm_sub_sq_real]
  rw [integral_add, integral_sub, integral_const_mul, h.consecutive]
  · have := b (n+1)
    rw [pow_succ, mul_inv] at this
    linarith only [this, b n]
  all_goals exact RV.int (by fun_prop)

lemma ae_limit [ProperSpace E] :
    ∃ g, RV g ∧ ∀ᵐ ω ∂μ, Tendsto (fun n => av n (fun i => f i ω)) atTop (𝓝 (g ω)) := by
  obtain ⟨C, b⟩ := h.bounded
  obtain ⟨g, mg, l⟩ := measurable_limit_of_tendsto_metrizable_ae (L := atTop)
    (fun n => (RV.av n h.rv).meas.aemeasurable) (h.differences.mono fun ω d =>
      cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist d))
  let s := {ω | ‖g ω‖ ≤ C}
  refine ⟨s.indicator g, ⟨mg.indicator (measurableSet_le mg.norm measurable_const),
    insert 0 (Metric.closedBall 0 C), (isCompact_closedBall _ _).insert 0, fun ω => ?_⟩, ?_⟩
  · by_cases p : ω ∈ s
    · rw [indicator_of_mem p]
      exact .inr (mem_closedBall_zero_iff.mpr p)
    · exact .inl (indicator_of_notMem p g)
  · filter_upwards [l] with ω l
    have p : ω ∈ s := le_of_tendsto' l.norm fun n => norm_av_le n fun i _ => b i ω
    rwa [indicator_of_mem p]

lemma ae_zero (hc : c = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => av n (fun i => f i ω)) atTop (𝓝 0) := by
  obtain ⟨_,b⟩ := h.second
  simp only [hc, zero_add] at b
  filter_upwards [ae_sum (fun n => RV.av n h.rv) b] with ω x
  exact tendsto_zero_iff_norm_tendsto_zero.mpr x.tendsto_atTop_zero

end ArrayLaw

lemma av_inner_limit {f : ℕ → Ω' → E} {g w : Ω' → E} {c : ℝ}
    (hf : ∀ i, RV (f i)) (hw : RV w) (b : ∃ C : ℝ, ∀ i ω, ‖f i ω‖ ≤ C)
    (l : ∀ᵐ ω ∂μ, Tendsto (fun n => av n (fun i => f i ω)) atTop (𝓝 (g ω)))
    (p : ∀ᶠ i in atTop, ∫ ω, ⟪f i ω, w ω⟫ ∂μ = c) :
    ∫ ω, ⟪g ω, w ω⟫ ∂μ = c := by
  obtain ⟨C,bd⟩ := b
  have h : Tendsto (fun n => ∫ ω, ⟪av n (fun i => f i ω), w ω⟫ ∂μ) atTop
      (𝓝 (∫ ω, ⟪g ω, w ω⟫ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => C * ‖w ω‖)
      (fun n => (RV.int (by fun_prop)).aestronglyMeasurable) (RV.int (by fun_prop)) ?_
      (l.mono fun _ k => k.inner tendsto_const_nhds)
    exact fun n => Eventually.of_forall fun ω =>
      (norm_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right
        (norm_av_le n (fun i _ => bd i ω)) (norm_nonneg _))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [block_escapes p] with n hn
  simp_rw [av_inner]
  rw [integral_av n (by intro; exact RV.int (by fun_prop)), av_congr n hn, av_const]

end
end OAI.NumberTheory.BSD.RADCOM.Trials
