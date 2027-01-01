/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OAI.NumberTheory.BSD.RADCOM.SplitVariance
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.SpecificLimits.Normed

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Filter MeasureTheory TopologicalSpace
noncomputable section

variable
  {X : Type*}
  [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]

private def test (X : Type*) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] (n : ℕ)
    : C(X, ℝ) :=
  denseSeq C(X, ℝ) n

private def coeff (X : Type*) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] (n : ℕ)
    : ℝ :=
  (1 / 2) ^ n / (1 + ‖test X n‖ ^ 2)

private def eval (n : ℕ) (p : ProbabilityMeasure X) : ℝ := ∫ x, test X n x ∂p

private def term (n : ℕ) (p : ProbabilityMeasure X) : ℝ := coeff X n * eval n p ^ 2

/-- Bounded strictly convex energy. -/
public def energy (p : ProbabilityMeasure X) : ℝ := ∑' n, term n p

omit [MetrizableSpace X] [BorelSpace X] in
private theorem norm_int_le (p : ProbabilityMeasure X) (f : C(X, ℝ)) : ‖∫ x, f x ∂p‖ ≤ ‖f‖ := by
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (p : Measure X))
      (Eventually.of_forall f.norm_coe_le_norm)

omit [MetrizableSpace X] in
private theorem cmInt (f : C(X, ℝ)) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem coeff_pos (n : ℕ) : 0 < coeff X n := by unfold coeff; positivity

omit [BorelSpace X] in
private theorem term_nonneg (n : ℕ) (p : ProbabilityMeasure X) : 0 ≤ term n p :=
  mul_nonneg (coeff_pos n).le (sq_nonneg _)

omit [BorelSpace X] in
private theorem term_bound (n : ℕ) (p : ProbabilityMeasure X) : term n p ≤ (1 / 2) ^ n := by
  have h : ‖eval n p‖ ≤ ‖test X n‖ := norm_int_le _ _
  unfold term coeff
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_abs]
  exact le_add_of_nonneg_of_le (by norm_num) (pow_le_pow_left₀ (abs_nonneg _) h 2)

omit [BorelSpace X] in
private theorem term_summable (p : ProbabilityMeasure X) : Summable (term · p) :=
  Summable.of_nonneg_of_le
    (fun n => term_nonneg n p)
    (fun n => term_bound n p)
    summable_geometric_two

omit [BorelSpace X] in
public theorem energy_le_two (p : ProbabilityMeasure X) : energy p ≤ 2 :=
  ((term_summable p).tsum_le_tsum (fun n => term_bound n p) summable_geometric_two).trans
    tsum_geometric_two.le

public theorem continuous_energy : Continuous (energy (X := X)) := by
  refine continuous_tsum (fun n => ?_) summable_geometric_two (fun n p => ?_)
  · exact continuous_const.mul ((ProbabilityMeasure.continuous_integral_continuousMap _).pow _)
  · rw [Real.norm_of_nonneg (term_nonneg _ _)]
    exact term_bound _ _

omit [MetrizableSpace X] in
private theorem continuous_test (p : ProbabilityMeasure X)
    : Continuous (fun f : C(X, ℝ) => ∫ x, f x ∂p) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  intro f g
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← integral_sub (cmInt _ _) (cmInt _ _)]
  exact norm_int_le p (f - g)

private theorem eq_of_test (p q : ProbabilityMeasure X) (h : ∀ n, eval n p = eval n q) : p = q := by
  have eq :=
    (denseRange_denseSeq C(X, ℝ)).equalizer (continuous_test p) (continuous_test q) (funext h)
  exact ProbabilityMeasure.toMeasure_injective (ext_of_forall_integral_eq_of_IsFiniteMeasure
    fun f => congrFun eq f.toContinuousMap)

variable [Nonempty X]

omit [BorelSpace X] in
private theorem mass_eval (μ : FiniteMeasure X) (n : ℕ)
    : (μ.mass : ℝ) * eval n μ.normalize = ∫ x, test X n x ∂μ := by
  conv_rhs => rw [μ.self_eq_mass_smul_normalize]
  rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
  rfl

/-- Weighted squared deviations of the two test averages from their pooled average. -/
private def variance (μ ν : FiniteMeasure X) (n : ℕ) : ℝ :=
  coeff X n * (μ.mass * (eval n μ.normalize - eval n (μ + ν).normalize) ^ 2 +
    ν.mass * (eval n ν.normalize - eval n (μ + ν).normalize) ^ 2)

omit [BorelSpace X] in
private theorem variance_nonneg (μ ν : FiniteMeasure X) (n : ℕ) : 0 ≤ variance μ ν n :=
  mul_nonneg (coeff_pos n).le (by positivity)

/-- The drop in mass-weighted energy under addition is the sum of the test variances. -/
private theorem hasSum_variance (μ ν : FiniteMeasure X) :
    HasSum (variance μ ν) (μ.mass * energy μ.normalize + ν.mass * energy ν.normalize -
      (μ + ν).mass * energy (μ + ν).normalize) := by
  have mass : ((μ + ν).mass : ℝ) = μ.mass + (ν.mass : ℝ) := measureReal_add_apply
  have tests (ρ : FiniteMeasure X) :
      HasSum (fun n => coeff X n * eval n ρ.normalize ^ 2) (energy ρ.normalize) :=
    (term_summable ρ.normalize).hasSum
  rw [mass]
  refine SplitVariance.hasSum_variance (tests (μ + ν)) (tests μ) (tests ν) ?_
  intro n
  rw [← mass, mass_eval, mass_eval, mass_eval, FiniteMeasure.toMeasure_add,
    integral_add_measure (cmInt _ _) (cmInt _ _)]

/-- Total mass-weighted squared displacement of both laws from their pooled law,
measured on the same dense family of tests as the energy. -/
public def energyVariance (μ ν : FiniteMeasure X) : ℝ := ∑' n, variance μ ν n

public theorem energyVariance_eq (μ ν : FiniteMeasure X) :
    energyVariance μ ν = μ.mass * energy μ.normalize + ν.mass * energy ν.normalize -
      (μ + ν).mass * energy (μ + ν).normalize :=
  (hasSum_variance μ ν).tsum_eq

public theorem energy_add_le (μ ν : FiniteMeasure X)
    : (μ + ν).mass * energy (μ + ν).normalize
      ≤ μ.mass * energy μ.normalize + ν.mass * energy ν.normalize :=
  sub_nonneg.mp ((hasSum_variance μ ν).nonneg (variance_nonneg μ ν))

public theorem normalize_eq_of_variance_nonpos (μ ν : FiniteMeasure X)
    (h : energyVariance μ ν ≤ 0) (hμ : 0 < (μ.mass : ℝ)) :
    μ.normalize = (μ + ν).normalize := by
  rw [energyVariance_eq] at h
  refine eq_of_test _ _ fun n => ?_
  have bound := le_hasSum (hasSum_variance μ ν) n (fun i _ => variance_nonneg μ ν i)
  -- Each test variance vanishes, and the left mass is positive.
  unfold variance at bound
  have deviations := nonpos_of_mul_nonpos_right (bound.trans h) (coeff_pos n)
  rw [← sub_eq_zero, ← sq_nonpos_iff]
  apply nonpos_of_mul_nonpos_right _ hμ
  refine le_trans (le_add_of_nonneg_right ?_) deviations
  positivity

public theorem normalize_eq_of_le_energy_add
    (μ ν : FiniteMeasure X)
    (h : μ.mass * energy μ.normalize + ν.mass * energy ν.normalize
      ≤ (μ + ν).mass * energy (μ + ν).normalize)
    (hμ : 0 < (μ.mass : ℝ))
    : μ.normalize = (μ + ν).normalize := by
  refine normalize_eq_of_variance_nonpos μ ν ?_ hμ
  rw [energyVariance_eq]
  exact sub_nonpos.mpr h

end
end OAI.NumberTheory.BSD.RADCOM.Split
