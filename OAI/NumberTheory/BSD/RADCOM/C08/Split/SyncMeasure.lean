/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.SyncAve
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split.Exchange

open Filter Finset MeasureTheory
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

/-- Symmetry, with the swaps implemented. -/
def Swaps (μ : Measure Ω) (s : Finset ℕ) {E : Type*} (f : ℕ → Ω → E) : Prop :=
  ∀ i ∉ s, ∀ j ∉ s, ∃ τ : Ω → Ω, MeasurePreserving τ μ μ ∧
    ∀ k ω, f k (τ ω) = f (Equiv.swap i j k) ω

structure SymSeq (μ : Measure Ω) (s : Finset ℕ) (c : ℝ) (f : ℕ → Ω → E) : Prop where
  bound : ∀ i ω, ‖f i ω‖ ≤ c
  meas : ∀ i, AEMeasurable (f i) μ
  swaps : Swaps μ s f

namespace SymSeq

variable {s : Finset ℕ} {c : ℝ}

theorem integral_reindex {τ : Ω → Ω} (hτ : MeasurePreserving τ μ μ)
    {f : Ω → ℝ} (hf : AEMeasurable f μ) {g : Ω → ℝ}
    (hg : ∀ ω, f (τ ω) = g ω) : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ := by
  calc
    _ = ∫ ω, f ω ∂(Measure.map τ μ) := by rw [hτ.map_eq]
    _ = ∫ ω, f (τ ω) ∂μ := integral_map hτ.measurable.aemeasurable <| by
      rw [hτ.map_eq]
      exact hf.aestronglyMeasurable
    _ = _ := by simp_rw [hg]

theorem ev_avoid (s : Finset ℕ) : ∀ᶠ n in atTop, ∀ i ∈ block n, i ∉ s := by
  apply eventually_block
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
  simp only [not_not]
  exact s.finite_toSet

section Scalar
variable {f : ℕ → Ω → ℝ} (hf : SymSeq μ s c f)
include hf

theorem integral_eq {i j : ℕ} (hi : i ∉ s) (hj : j ∉ s) :
    ∫ ω, f i ω ∂μ = ∫ ω, f j ω ∂μ := by
  obtain ⟨τ,hτ,he⟩ := hf.swaps i hi j hj
  exact integral_reindex hτ (hf.meas i) (fun ω => by simp [he])

def A (f : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := blockAvg (f · ω) n

theorem bound_A (n : ℕ) (ω : Ω) : ‖A f n ω‖ ≤ c :=
  norm_blockAvg_le fun i _ => hf.bound i ω

theorem meas_A (n : ℕ) : AEMeasurable (A f n) μ :=
  ((block n).aemeasurable_fun_sum (fun i _ => hf.meas i)).const_smul (((4 : ℝ)^n)⁻¹)

theorem int_mul_A {g : Ω → ℝ} (hg : Integrable g μ) (n : ℕ) :
    Integrable (fun ω => g ω * A f n ω) μ :=
  hg.mul_bdd (hf.meas_A n).aestronglyMeasurable (.of_forall (hf.bound_A n))

theorem integral_mul_A {g : Ω → ℝ} (hg : Integrable g μ) (n : ℕ) :
    ∫ ω, g ω * A f n ω ∂μ = blockAvg (fun i => ∫ ω, g ω * f i ω ∂μ) n := by
  unfold A blockAvg
  simp_rw [mul_smul_comm, mul_sum]
  rw [integral_smul, integral_finsetSum]
  exact fun i _ => hg.mul_bdd (hf.meas i).aestronglyMeasurable (.of_forall (hf.bound i))

theorem integral_mul_diff {g : Ω → ℝ} (hg : Integrable g μ) (n m : ℕ) :
    ∫ ω, g ω * (A f n ω - A f m ω) ∂μ =
      blockAvg (fun i => ∫ ω, g ω * f i ω ∂μ) n -
      blockAvg (fun i => ∫ ω, g ω * f i ω ∂μ) m := by
  simp_rw [mul_sub]
  rw [integral_sub (hf.int_mul_A hg n) (hf.int_mul_A hg m),
    hf.integral_mul_A hg, hf.integral_mul_A hg]

variable [IsProbabilityMeasure μ]

theorem int (i : ℕ) : Integrable (f i) μ :=
  .of_bound (hf.meas i).aestronglyMeasurable _ (.of_forall (hf.bound i))

theorem covariance_diff (i n m : ℕ)
    (hn : ∀ k ∈ block n, k ∉ s) (hm : ∀ k ∈ block m, k ∉ s) :
    ‖∫ ω, (A f n ω - A f m ω) * f i ω ∂μ‖ ≤
      ((4:ℝ)^n)⁻¹ * (c^2 + c^2) + ((4:ℝ)^m)⁻¹ * (c^2 + c^2) := by
  simp_rw [mul_comm _ (f i _)]
  rw [hf.integral_mul_diff (hf.int i)]
  let a k := ∫ ω, f i ω * f k ω ∂μ
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset (insert i s)
  simp only [mem_insert, not_or] at hj
  have off (k : ℕ) (hk : k ∉ s) (hne : k ≠ i) : a k = a j := by
    obtain ⟨τ,hτ,he⟩ := hf.swaps k hk j hj.2
    exact integral_reindex hτ ((hf.meas i).mul (hf.meas k)) fun ω => by
      rw [Pi.mul_apply, he, he, Equiv.swap_apply_of_ne_of_ne hne.symm (Ne.symm hj.1),
          Equiv.swap_apply_left]
  have bd (k : ℕ) : ‖a k‖ ≤ c^2 := by
    calc
      _ ≤ c^2 * μ.real Set.univ := norm_integral_le_of_norm_le_const <| by
        filter_upwards with ω
        rw [norm_mul, sq]
        exact mul_le_mul (hf.bound i ω) (hf.bound k ω) (norm_nonneg _)
          ((norm_nonneg _).trans (hf.bound i ω))
      _ = _ := by simp

  have close (r : ℕ) (hr : ∀ k ∈ block r, k ∉ s) :
      ‖blockAvg a r - a j‖ ≤ ((4:ℝ)^r)⁻¹ * (c^2 + c^2) := by
    rw [← blockAvg_const (a j) r, ← blockAvg_sub]
    refine (norm_blockAvg ..).trans ?_
    calc
      _ ≤ blockAvg (fun k => if k = i then c^2 + c^2 else 0) r := blockAvg_le <| by
        intro k hk
        split
        · exact (norm_sub_le ..).trans (add_le_add (bd k) (bd j))
        · rename_i hne
          rw [off k (hr k hk) hne, sub_self, norm_zero]
      _ ≤ _ := by
        rw [blockAvg, smul_eq_mul, sum_ite_eq']
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        split
        · exact le_rfl
        · positivity
  change ‖blockAvg a n - blockAvg a m‖ ≤ _
  rw [← sub_sub_sub_cancel_right _ _ (a j)]
  exact (norm_sub_le ..).trans (add_le_add (close n hn) (close m hm))

theorem ae_tendsto :
    ∀ᵐ ω ∂μ, Tendsto (fun n => A f n ω) atTop (𝓝 (avg (f · ω))) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ev_avoid s)
  have geom := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (by norm_num)).mul_right (Real.sqrt (8*c^2 + 1))
  suffices ∀ᵐ ω ∂μ, ∃ l : ℝ, Tendsto (fun n => A f (n+k) ω) atTop (𝓝 l) by
    filter_upwards [this] with ω h
    obtain ⟨l,hl⟩ := h
    have hl' := (tendsto_add_atTop_iff_nat k).mp hl
    rwa [avg_eq (f := (f · ω)) hl']
  refine Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (hf.meas_A (n+k)).aestronglyMeasurable)
    (by norm_num : (1:ℝ≥0∞) ≤ 2) geom.tsum_ofReal_ne_top ?_
  intro N n m hn hm
  have hA (j) : MemLp (A f j) 2 μ :=
    .of_bound (hf.meas_A j).aestronglyMeasurable _ (.of_forall (hf.bound_A j))
  have d := (hA (n+k)).sub (hA (m+k))
  rw [← ofReal_lpNorm d, ENNReal.ofReal_lt_ofReal_iff (by positivity),
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) d.aestronglyMeasurable]
  rw [show (2:ℝ≥0∞).toReal = 2 by norm_num, ← one_div (2:ℝ), ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_lt' (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    one_div, pow_right_comm, inv_pow (2:ℝ) 2, show (2:ℝ)^2 = 4 by norm_num, inv_pow]
  have b i := hf.covariance_diff i (n+k) (m+k) (hk _ (by omega)) (hk _ (by omega))
  simp_rw [Pi.sub_apply, sq (A f _ _ - A f _ _)]
  have hd : Integrable (fun ω => A f (n+k) ω - A f (m+k) ω) μ :=
    d.integrable (by norm_num)
  rw [hf.integral_mul_diff hd]
  refine lt_of_le_of_lt ((le_abs_self _).trans ((abs_sub ..).trans (add_le_add
    (norm_blockAvg_le fun i _ => b i) (norm_blockAvg_le fun i _ => b i)))) ?_
  have h n (hn : N ≤ n) : ((4:ℝ)^(n+k))⁻¹ ≤ ((4:ℝ)^N)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  nlinarith only [mul_le_mul_of_nonneg_right (h n hn) (sq_nonneg c),
    mul_le_mul_of_nonneg_right (h m hm) (sq_nonneg c), show 0 < ((4:ℝ)^N)⁻¹ by positivity]

theorem meas_avg_real : AEMeasurable (fun ω => avg (f · ω)) μ :=
  aemeasurable_of_tendsto_metrizable_ae atTop hf.meas_A hf.ae_tendsto

/-- Expectation of the mean of an exchangeable bounded scalar sequence. -/
theorem integral_avg (i : ℕ) (hi : i ∉ s) :
    ∫ ω, avg (f · ω) ∂μ = ∫ ω, f i ω ∂μ := by
  refine tendsto_nhds_unique
    (tendsto_integral_of_dominated_convergence _
      (fun n => (hf.meas_A n).aestronglyMeasurable)
      (integrable_const c) (fun n => .of_forall (hf.bound_A n))
      hf.ae_tendsto) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ev_avoid s] with n hn
  have h := hf.integral_mul_A (integrable_const (1:ℝ)) n
  simp only [one_mul] at h
  rw [h]
  exact (blockAvg_const _ n).symm.trans
    (blockAvg_congr fun j hj => hf.integral_eq hi (hn j hj))

end Scalar

variable [IsProbabilityMeasure μ]
  [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E]
  {f : ℕ → Ω → E}

/-- The pointwise mean of an exchangeable bounded sequence is AE measurable. -/
theorem meas_avg (hf : SymSeq μ s c f) :
    AEMeasurable (fun ω => avg (f · ω)) μ := by
  have coord (L : E →L[ℝ] ℝ) :
      AEMeasurable (fun ω => L (avg (f · ω))) μ := by
    have h : SymSeq μ s (‖L‖*c) (fun i ω => L (f i ω)) := by
      refine ⟨fun i ω => (L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hf.bound i ω) (norm_nonneg _)),
        fun i => L.continuous.measurable.comp_aemeasurable (hf.meas i), ?_⟩
      intro i hi j hj
      obtain ⟨τ,hτ,he⟩ := hf.swaps i hi j hj
      exact ⟨τ,hτ,fun k ω => congrArg L (he k ω)⟩
    exact h.meas_avg_real.congr (.of_forall fun ω =>
      (avg_map (fun i => hf.bound i ω) L).symm)
  let := FiniteDimensional.proper ℝ E
  let b := Module.finBasis ℝ E
  exact (univ.aemeasurable_fun_sum (fun i _ =>
      (coord ((b.coord i).toContinuousLinearMap)).smul_const (b i))).congr
    (.of_forall fun _ => b.sum_repr _)

end SymSeq

end OAI.NumberTheory.BSD.RADCOM.Split.Exchange
