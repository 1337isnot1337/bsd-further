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
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Topology.ContinuousMap.Ordered

noncomputable section

/-!
# Density of triangle support functions

On the unit sphere of a finite-dimensional real inner product space, the support functions of
triangles with one vertex at the origin span a dense subspace of the continuous real
functions. The triangle integrals determine the measure on each open hemisphere by
projecting onto an affine hyperplane.
-/

/-! # Hemisphere projections determined by triangle supports -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Sph" => Metric.sphere (0 : E) 1

private theorem integrable_sphere {ρ : Measure Sph} [IsFiniteMeasure ρ]
    {f : Sph → ℝ} (hf : Continuous f) : Integrable f ρ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem hemisphere_hinge_limit (ρ : Measure Sph) [IsFiniteMeasure ρ] (v w : E) :
    Tendsto (fun a : ℝ => ∫ x : Sph, max (max 0 (a * ⟪(x:E), v⟫)) ⟪(x:E), w⟫ -
      max 0 (a * ⟪(x:E), v⟫) ∂ρ) atTop
      (𝓝 (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ)) := by
  let H := {x : Sph | ⟪(x:E), v⟫ ≤ 0}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hH]
  apply tendsto_integral_filter_of_dominated_convergence (fun x : Sph => |⟪(x:E), w⟫|)
  · exact .of_forall fun a => by fun_prop
  · refine .of_forall fun a => ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    calc
      _ ≤ max 0 ⟪(x:E), w⟫ := by grind
      _ ≤ _ := max_le (abs_nonneg _) (le_abs_self _)
  · exact integrable_sphere (by fun_prop)
  · refine ae_of_all _ fun x => ?_
    by_cases hx : ⟪(x:E), v⟫ ≤ 0
    · rw [indicator_of_mem (show x ∈ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
      simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hx)]
    · rw [indicator_of_notMem (show x ∉ H from hx)]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (⟪(x:E), w⟫ / ⟪(x:E), v⟫)] with a ha
      have hle := (div_le_iff₀ (lt_of_not_ge hx)).mp ha
      simp [max_eq_left (hle.trans (le_max_right 0 _))]

private theorem hinge_eq {μ ν : Measure Sph} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν)
    (v w : E) : (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ν := by
  refine tendsto_nhds_unique (hemisphere_hinge_limit μ v w)
    ((hemisphere_hinge_limit ν v w).congr fun a => ?_)
  rw [integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop)),
    integral_sub (integrable_sphere (by fun_prop)) (integrable_sphere (by fun_prop))]
  have h0 := h (a • v) 0
  simp only [inner_zero_right, max_eq_left (le_max_left _ _), real_inner_smul_right] at h0
  simpa only [real_inner_smul_right, h0] using congrArg
    (· - ∫ x : Sph, max 0 (a * ⟪(x:E), v⟫) ∂ν) (h (a • v) w).symm

/-- Weight by the positive part of the projection onto w. On its open hemisphere
the chart x ↦ x / ⟪x,w⟫ turns affine half-spaces into hemispheres. Their weighted
masses determine every one-dimensional marginal of the image measure. -/
private theorem hemisphere_eq {μ ν : Measure Sph} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : E) (h : ∀ v : E, (∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂μ) =
      ∫ x in {x : Sph | ⟪(x:E), v⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ν) :
    μ.restrict {x : Sph | 0 < ⟪(x:E), w⟫} = ν.restrict {x : Sph | 0 < ⟪(x:E), w⟫} := by
  let d (x : Sph) := ENNReal.ofReal (max 0 ⟪(x:E), w⟫)
  let chart (x : Sph) := ⟪(x:E), w⟫⁻¹ • (x:E)
  have hd : Measurable d := by unfold d; fun_prop
  have hc : Measurable chart := by unfold chart; fun_prop
  have pos (x : Sph) : d x ≠ 0 ↔ 0 < ⟪(x:E), w⟫ := by
    simp [d, ENNReal.ofReal_eq_zero]
  have fin (ρ : Measure Sph) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.withDensity d) := by
    have : IsLocallyFiniteMeasure (ρ.withDensity d) :=
      IsLocallyFiniteMeasure.withDensity_ofReal (f := fun x : Sph => max 0 ⟪(x:E), w⟫)
        (by fun_prop)
    infer_instance
  have law (ρ : Measure Sph) [IsFiniteMeasure ρ] (z : E) (a : ℝ) :
      ((ρ.withDensity d).map fun x => ⟪chart x, z⟫) (Iic a) =
      ENNReal.ofReal (∫ x in {x : Sph | ⟪(x:E), z - a • w⟫ ≤ 0}, max 0 ⟪(x:E), w⟫ ∂ρ) := by
    have hs : {x | ⟪chart x, z⟫ ≤ a} =ᵐ[ρ.withDensity d]
        {x : Sph | ⟪(x:E), z - a • w⟫ ≤ 0} := by
      apply (ae_withDensity_iff hd).2
      refine ae_of_all _ fun x hx => propext ?_
      change ⟪⟪(x:E), w⟫⁻¹ • (x:E), z⟫ ≤ a ↔ ⟪(x:E), z - a • w⟫ ≤ 0
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, sub_nonpos,
        inv_mul_le_iff₀' ((pos x).mp hx)]
    rw [Measure.map_apply (hc.inner_const (𝕜 := ℝ) (c := z)) measurableSet_Iic]
    change ρ.withDensity d {x | ⟪chart x, z⟫ ≤ a} = _
    rw [measure_congr hs,
      withDensity_apply _ (measurableSet_le (by fun_prop) measurable_const)]
    exact (ofReal_integral_eq_lintegral_ofReal (f := fun x : Sph => max 0 ⟪(x:E), w⟫)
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
  let unit (y : E) := ‖y‖⁻¹ • y
  have recover (ρ : Measure Sph) :
      ((ρ.withDensity d).map chart).map unit = (ρ.withDensity d).map Subtype.val := by
    rw [Measure.map_map (by unfold unit; fun_prop) hc]
    apply Measure.map_congr
    apply (ae_withDensity_iff hd).2
    refine ae_of_all _ fun x hx => ?_
    have hp := (pos x).mp hx
    change ‖chart x‖⁻¹ • chart x = (x:E)
    have ht : ‖chart x‖ = ⟪(x:E), w⟫⁻¹ := by simp [chart, norm_smul, abs_of_pos hp]
    rw [ht, inv_inv]
    exact smul_inv_smul₀ hp.ne' _
  have eq : μ.withDensity d = ν.withDensity d := by
    apply (MeasurableEmbedding.subtype_coe
      (Metric.isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet).map_injective
    rw [← recover μ, push, recover]
  have undo (ρ : Measure Sph) :
      ((ρ.withDensity d).restrict {x : Sph | 0 < ⟪(x:E), w⟫}).withDensity (fun x => (d x)⁻¹) =
      ρ.restrict {x : Sph | 0 < ⟪(x:E), w⟫} := by
    have hs : MeasurableSet {x : Sph | 0 < ⟪(x:E), w⟫} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [restrict_withDensity hs]
    exact withDensity_inv_same hd ((ae_restrict_mem hs).mono fun x hx => (pos x).mpr hx)
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  rw [← undo μ, eq, undo]

open TopologicalSpace in
theorem eq_of_triangle_integrals (μ ν : Measure Sph)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ v w : E, (∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂μ) =
      ∫ x : Sph, max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫ ∂ν) : μ = ν := by
  have cover : ⋃ n : ℕ, {x : Sph | 0 < ⟪(x:E), denseSeq E n⟫} = univ := by
    refine iUnion_eq_univ_iff.mpr fun x => ?_
    have hx : {w : E | 0 < ⟪(x:E), w⟫} ∈ 𝓝 (x:E) :=
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).mem_nhds
        (by simp)
    obtain ⟨_, ⟨n,rfl⟩, hn⟩ := (denseRange_denseSeq E).inter_nhds_nonempty hx
    exact ⟨n,hn⟩
  exact Measure.ext_of_iUnion_eq_univ cover fun n =>
    hemisphere_eq _ (fun v => hinge_eq h v _)

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Decomposition of a real continuous functional into positive functionals -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem norm_sup_zero_add_le (f g : C(X, ℝ)) :
    ‖(f + g) ⊔ 0‖ ≤ ‖f ⊔ 0‖ + ‖g ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |max (f x + g x) 0| ≤ _
  rw [abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have hf := (f ⊔ 0).apply_le_norm x
    have hg := (g ⊔ 0).apply_le_norm x
    change max (f x) 0 ≤ _ at hf
    change max (g x) 0 ≤ _ at hg
    exact add_le_add ((le_max_left _ _).trans hf) ((le_max_left _ _).trans hg)
  · positivity

private theorem norm_sup_zero_smul (c : ℝ) (hc : 0 ≤ c) (f : C(X, ℝ)) :
    ‖(c • f) ⊔ 0‖ = c * ‖f ⊔ 0‖ := by
  have h : (c • f) ⊔ 0 = c • (f ⊔ 0) := by
    ext x
    change max (c * f x) 0 = c * max (f x) 0
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem norm_le_parts (f : C(X, ℝ)) : ‖f‖ ≤ ‖f ⊔ 0‖ + ‖(-f) ⊔ 0‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  have hf := (f ⊔ 0).apply_le_norm x
  have hn := ((-f) ⊔ 0).apply_le_norm x
  change max (f x) 0 ≤ _ at hf
  change max (-f x) 0 ≤ _ at hn
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (-f x) 0, norm_nonneg (f ⊔ 0)]
  · linarith [le_max_left (f x) 0, norm_nonneg ((-f) ⊔ 0)]

/-- Every real continuous functional on continuous functions on a compact space
is the difference of two positive linear maps. -/
theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ)) :=
    { carrier := {p | p.1 = p.2}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ congrArg₂ (· + ·) ha hb
      smul_mem' := fun c _ ha ↦ congrArg (c • ·) ha }
  let F : (C(X, ℝ) × C(X, ℝ)) →ₗ.[ℝ] ℝ :=
    ⟨D, L.toLinearMap.comp ((LinearMap.fst ℝ _ _).comp D.subtype)⟩
  let B (p : C(X, ℝ) × C(X, ℝ)) := ‖L‖ * (‖p.1 ⊔ 0‖ + ‖(-p.2) ⊔ 0‖)
  obtain ⟨G, hdiag, hG⟩ := exists_extension_of_le_sublinear F B
    (by
      intro c hc p
      change ‖L‖ * (‖(c • p.1) ⊔ 0‖ + ‖(-(c • p.2)) ⊔ 0‖) = c * B p
      rw [← smul_neg, norm_sup_zero_smul c hc.le, norm_sup_zero_smul c hc.le]
      dsimp [B]
      ring)
    (by
      intro p q
      change ‖L‖ * (‖(p.1 + q.1) ⊔ 0‖ + ‖(-(p.2 + q.2)) ⊔ 0‖) ≤ B p + B q
      rw [neg_add]
      dsimp [B]
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
      linarith [norm_sup_zero_add_le p.1 q.1, norm_sup_zero_add_le (-p.2) (-q.2)])
    (by
      intro p
      have hp : p.val.1 = p.val.2 := p.property
      change L p.val.1 ≤ ‖L‖ * (‖p.val.1 ⊔ 0‖ + ‖(-p.val.2) ⊔ 0‖)
      rw [← hp]
      exact (le_abs_self _).trans <| (L.le_opNorm _).trans <|
        mul_le_mul_of_nonneg_left (norm_le_parts _) L.opNorm_nonneg)
  let P := G.comp (LinearMap.inl ℝ C(X, ℝ) C(X, ℝ))
  let N := -G.comp (LinearMap.inr ℝ C(X, ℝ) C(X, ℝ))
  have hP (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ P f := by
    have h := hG (-f, 0)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    have hneg : (-f, (0 : C(X, ℝ))) = -(f, 0) := by simp
    have hbound : B (-f, 0) = 0 := by simp [B, sup_eq_right.mpr hf']
    rw [hbound, hneg, map_neg, neg_nonpos] at h
    exact h
  have hN (f : C(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ N f := by
    have h := hG (0, f)
    have hf' : -f ≤ 0 := fun x ↦ neg_nonpos.mpr (hf x)
    simpa [B, sup_eq_right.mpr hf', N] using h
  refine ⟨{ P with monotone' := fun a b h ↦ ?_ }, { N with monotone' := fun a b h ↦ ?_ }, ?_⟩
  · simpa using hP (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · simpa using hN (b - a) (fun x ↦ sub_nonneg.mpr (h x))
  · intro f
    have h := (hdiag ⟨(f, f), rfl⟩).symm
    change L f = G (f, 0) - -G (0, f)
    change L f = G (f, f) at h
    rw [h, sub_neg_eq_add, ← map_add]
    simp

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Uniform density from separation of finite Borel measures -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open Set MeasureTheory
open scoped CompactlySupported

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem exists_measure_of_positiveLinearMap (P : C(X, ℝ) →ₚ[ℝ] ℝ) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℝ), ∫ x, f x ∂μ = P f := by
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ P f.toContinuousMap
      map_add' := fun f g ↦ P.map_add _ _
      map_smul' := fun c f ↦ P.map_smul _ _
      monotone' := fun _ _ h ↦ P.monotone h }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f ↦ ?_⟩
  let fc : C_c(X, ℝ) := ⟨f, HasCompactSupport.of_compactSpace _⟩
  exact RealRMK.integral_rieszMeasure Λ fc

/-- A family which determines finite Borel measures on a compact Hausdorff
space spans a uniformly dense subspace of the real continuous functions. -/
theorem dense_span_of_separates_measures (S : Set C(X, ℝ))
    (hsep : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ f ∈ S, ∫ x, f x ∂μ = ∫ x, f x ∂ν) → μ = ν) :
    Dense (Submodule.span ℝ S : Set C(X, ℝ)) := by
  intro f
  by_contra hf
  let M := (Submodule.span ℝ S).topologicalClosure
  have hf' : f ∉ M := hf
  obtain ⟨L, c, hM, hfc⟩ := geometric_hahn_banach_closed_point M.convex
    (Submodule.isClosed_topologicalClosure _) hf'
  have hzero (g : C(X, ℝ)) (hg : g ∈ M) : L g = 0 := by
    by_contra h
    have hc := hM ((c / L g) • g) (M.smul_mem _ hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at hc
    exact hc.false
  obtain ⟨P, N, hL⟩ := exists_positiveLinearMap_sub L
  obtain ⟨μ, hμ, hP⟩ := exists_measure_of_positiveLinearMap P
  obtain ⟨ν, hν, hN⟩ := exists_measure_of_positiveLinearMap N
  have heq := hsep μ ν fun g hg ↦ by
    rw [hP, hN]
    exact sub_eq_zero.mp ((hL g).symm.trans
      (hzero g ((Submodule.span ℝ S).le_topologicalClosure (Submodule.subset_span hg))))
  have hLf : L f = 0 := by rw [hL, ← hP, ← hN, heq, sub_self]
  have h0 := hM 0 M.zero_mem
  simp only [map_zero] at h0
  exact (h0.trans hfc).ne' hLf

end

section
open scoped RealInnerProductSpace

/-- On a Euclidean sphere, triangular support functions (max of two linear forms and zero)
span densely for the uniform norm. -/
public theorem dense_triangles (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Dense (Submodule.span ℝ
      {f | ∃ v w : E, ∀ x : Metric.sphere (0:E) 1,
        (f : C(_, ℝ)) x = max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫}
        : Set C(Metric.sphere (0:E) 1, ℝ)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  apply dense_span_of_separates_measures
  intro μ ν _ _ h
  apply eq_of_triangle_integrals μ ν
  intro v w
  exact h ⟨fun x => max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫, by fun_prop⟩
    ⟨v,w,fun _ => rfl⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments
