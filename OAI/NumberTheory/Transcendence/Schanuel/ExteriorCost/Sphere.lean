/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/-
Modified and combined from openai/math, Apache-2.0 (see LICENSE).
Sources 231fff3d84657fd4e36282e32c099d048bbe6b68,
OAI/LinearAlgebra/SpectralBooks, basenames
TriangleDensity IntervalMoments SphereProjections HemisphereMoments
TriangleMeasure RieszSplit TriangleSpan.
Module port; using the simpler triangle family at the end.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Topology.ContinuousMap.Lattice

noncomputable section

/-!
# Triangle integrals determine a measure on the sphere

On the unit sphere of a finite-dimensional real inner product space, a finite measure is
determined by the integrals of the support functions of triangles with one vertex at the
origin. These integrals determine the measure on each open hemisphere by projecting onto
an affine hyperplane.
-/

/-! # Hemisphere projections determined by triangle supports -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Sph" => Metric.sphere (0 : E) 1

private theorem integrable_sphere
    {ρ : Measure Sph} [IsFiniteMeasure ρ] {f : Sph → ℝ} (hf : Continuous f)
    : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hemisphere_hinge_limit (ρ : Measure Sph) [IsFiniteMeasure ρ] (v w : E)
    : Tendsto
      (fun a : ℝ =>
        ∫ x : Sph, max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
          max 0 (a * ⟪(x:E), v⟫) ∂ρ)
      atTop (𝓝 (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Sph => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, max_comm (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫]
    simpa only [max_eq_right (le_max_left 0 (a * ⟪(x:E), v⟫)), sub_zero] using
      (abs_max_sub_max_le_abs ⟪(x:E), w⟫ 0 (max 0 (a * ⟪(x:E), v⟫)))
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [indicator_of_mem (show x ∈ H from hx),
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [indicator_of_notMem (show x ∉ H from hx), max_eq_left (hle.trans (le_max_right 0 _))]

private theorem hinge_eq
    {μ ν : Measure Sph} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E,
      (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ)
        = ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E)
    : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂μ)
      = ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ν := by
  refine tendsto_nhds_unique (hemisphere_hinge_limit μ v w)
    ((hemisphere_hinge_limit ν v w).congr fun a => ?_)
  rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
    integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
  -- The subtracted term is the same triangle support with w = 0.
  have hw := h (a • v) w
  have h0 := h (a • v) 0
  simp only [real_inner_smul_right, inner_zero_right, max_eq_left (le_max_left _ _)] at hw h0
  rw [hw, h0]

/--
Weight by the positive part of the projection onto w. On its open hemisphere
the chart x ↦ x / ⟪x,w⟫ turns affine half-spaces into hemispheres. Their weighted
masses determine every one-dimensional marginal of the image measure.
-/
private theorem hemisphere_eq
    {μ ν : Measure Sph} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : E)
    (h : ∀ v : E,
      (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂μ)
        = ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ν)
    : μ.restrict {x : Sph | 0 < ⟪(x:E), w⟫} = ν.restrict {x : Sph | 0 < ⟪(x:E), w⟫} := by
  let d (x : Sph) := ENNReal.ofReal (max 0 ⟪(x:E), w⟫)
  let chart (x : Sph) := ⟪(x:E), w⟫⁻¹ • (x : E)
  have hd : Measurable d := by unfold d; fun_prop
  have hc : Measurable chart := by unfold chart; fun_prop
  have pos (x : Sph) : d x ≠ 0 ↔ 0 < ⟪(x:E), w⟫ := by simp [d, ENNReal.ofReal_eq_zero]
  have fin (ρ : Measure Sph) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.withDensity d) := by
    have : IsLocallyFiniteMeasure (ρ.withDensity d) :=
      IsLocallyFiniteMeasure.withDensity_ofReal (f := fun x : Sph => max 0 ⟪(x:E), w⟫) (by fun_prop)
    infer_instance
  have law (ρ : Measure Sph) [IsFiniteMeasure ρ] (z : E) (a : ℝ)
      : ((ρ.withDensity d).map fun x => ⟪chart x, z⟫) (Iic a)
        = ENNReal.ofReal (∫ x in {x : Sph | ⟪(x:E), z - a • w⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ) := by
    have hs
        : {x | ⟪chart x, z⟫ ≤ a} =ᵐ[ρ.withDensity d]
          {x : Sph | ⟪(x:E), z - a • w⟫ ≤ 0} := by
      apply (ae_withDensity_iff hd).2
      refine ae_of_all _ fun x hx => propext ?_
      change ⟪⟪(x:E), w⟫⁻¹ • (x:E), z⟫ ≤ a ↔ ⟪(x:E), z - a • w⟫ ≤ 0
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, sub_nonpos,
        inv_mul_le_iff₀' ((pos x).mp hx)]
    rw [Measure.map_apply (hc.inner_const (𝕜 := ℝ) (c := z)) measurableSet_Iic]
    change ρ.withDensity d {x | ⟪chart x, z⟫ ≤ a} = _
    rw [measure_congr hs, withDensity_apply _ (measurableSet_le (by fun_prop) measurable_const)]
    exact (ofReal_integral_eq_lintegral_ofReal
      (f := fun x : Sph => max 0 ⟪(x:E), w⟫)
      (integrable_sphere (by fun_prop)) (ae_of_all _ fun _ => le_max_left _ _)).symm
  let := fin μ
  let := fin ν
  have push : (μ.withDensity d).map chart = (ν.withDensity d).map chart := by
    apply Measure.ext_of_charFun
    funext z
    rw [charFun_map_eq_charFun_map_inner_one hc.aemeasurable,
      charFun_map_eq_charFun_map_inner_one hc.aemeasurable]
    apply congrArg (fun ρ : Measure ℝ => charFun ρ (1 : ℝ))
    apply Measure.ext_of_Iic
    intro a
    rw [law, law, h]
  -- Radial normalization inverts the chart wherever the weight is positive.
  have hn : Measurable (NormedSpace.normalize : E → E) := by
    unfold NormedSpace.normalize
    fun_prop
  have recover (ρ : Measure Sph)
      : ((ρ.withDensity d).map chart).map NormedSpace.normalize =
        (ρ.withDensity d).map Subtype.val := by
    rw [Measure.map_map hn hc]
    apply Measure.map_congr
    apply (ae_withDensity_iff hd).2
    refine ae_of_all _ fun x hx => ?_
    change NormedSpace.normalize (⟪(x : E), w⟫⁻¹ • (x : E)) = (x : E)
    rw [NormedSpace.normalize_smul_of_pos (inv_pos.mpr ((pos x).mp hx))]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one (by simp)
  have eq : μ.withDensity d = ν.withDensity d := by
    apply (MeasurableEmbedding.subtype_coe (Metric.isClosed_sphere (x := (0 : E))
      (ε := 1)).measurableSet).map_injective
    rw [← recover μ, push, recover]
  have undo (ρ : Measure Sph)
      : ((ρ.withDensity d).restrict {x : Sph | 0 < ⟪(x:E), w⟫}).withDensity (fun x => (d x)⁻¹)
        = ρ.restrict {x : Sph | 0 < ⟪(x:E), w⟫} := by
    have hs : MeasurableSet {x : Sph | 0 < ⟪(x:E), w⟫} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [restrict_withDensity hs]
    exact withDensity_inv_same hd ((ae_restrict_mem hs).mono fun x hx => (pos x).mpr hx)
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  rw [← undo μ, eq, undo]

/-- The integrals of triangle supports with one vertex at the origin determine a finite measure. -/
public theorem eq_of_triangle_integrals
    (μ ν : Measure Sph) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E,
      (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ)
        = ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    : μ = ν := by
  -- Each point lies in the open hemisphere centered at that point.
  let H (w : Sph) := {x : Sph | 0 < ⟪(x : E), (w : E)⟫}
  have hH (w : Sph) : H w ∈ 𝓝 w :=
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).mem_nhds
      (by simp)
  obtain ⟨centers, cover⟩ := CompactSpace.elim_nhds_subcover H hH
  exact Measure.ext_of_biUnion_eq_univ centers.countable_toSet cover fun w _ =>
    hemisphere_eq (w : E) (fun v => hinge_eq h v w)

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # The measure of a positive functional -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open Set MeasureTheory
open scoped CompactlySupported

section

variable
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

public theorem exists_measure_of_positiveLinearMap (P : C(X, ℝ) →ₚ[ℝ] ℝ)
    : ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂μ = P f := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := {
    toFun := fun f ↦ P f.toContinuousMap
    map_add' := fun f g ↦ P.map_add _ _
    map_smul' := fun c f ↦ P.map_smul _ _
    monotone' := fun _ _ h ↦ P.monotone h
  }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f ↦ ?_⟩
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ fc

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments
