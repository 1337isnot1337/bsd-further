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

/-- Every real continuous functional on continuous functions on a compact space
is the difference of two positive linear maps. -/
theorem exists_positiveLinearMap_sub (L : C(X, ℝ) →L[ℝ] ℝ) :
    ∃ P N : C(X, ℝ) →ₚ[ℝ] ℝ, ∀ f, L f = P f - N f := by
  -- On the diagonal the cone condition says ‖f‖ ≤ t. The free scalar
  -- makes this subspace majorizing even when the two functions differ.
  let K : PointedCone ℝ (C(X, ℝ) × C(X, ℝ) × ℝ) :=
    { carrier := {p | 0 ≤ p.2.2 ∧ ∀ x, -p.2.2 ≤ p.1 x ∧ p.2.1 x ≤ p.2.2}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ ⟨add_nonneg ha.1 hb.1, fun x ↦
        ⟨by simpa only [← neg_add] using! add_le_add (ha.2 x).1 (hb.2 x).1,
          add_le_add (ha.2 x).2 (hb.2 x).2⟩⟩
      smul_mem' := fun ⟨c,hc⟩ _ ha ↦ ⟨mul_nonneg hc ha.1, fun x ↦
        ⟨by simpa only [mul_neg] using! mul_le_mul_of_nonneg_left (ha.2 x).1 hc,
          mul_le_mul_of_nonneg_left (ha.2 x).2 hc⟩⟩ }
  let D : Submodule ℝ (C(X, ℝ) × C(X, ℝ) × ℝ) :=
    { carrier := {p | p.1 = p.2.1}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ congrArg₂ (· + ·) ha hb
      smul_mem' := fun c _ ha ↦ congrArg (c • ·) ha }
  let F : (C(X, ℝ) × C(X, ℝ) × ℝ) →ₗ.[ℝ] ℝ :=
    ⟨D, { toFun p := L p.val.1 + ‖L‖ * p.val.2.2
          map_add' := by intros; simp; ring
          map_smul' := by intros; simp; ring }⟩
  obtain ⟨G, hdiag, hG⟩ := riesz_extension K F
    (by
      intro p hp
      have h : ‖p.val.1‖ ≤ p.val.2.2 := by
        refine (ContinuousMap.norm_le _ hp.1).mpr fun x ↦ abs_le.mpr ⟨(hp.2 x).1, ?_⟩
        rw [show p.val.1 = p.val.2.1 from p.property]
        exact (hp.2 x).2
      change 0 ≤ L p.val.1 + ‖L‖ * p.val.2.2
      exact neg_le_iff_add_nonneg.mp (abs_le.mp ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left h L.opNorm_nonneg))).1)
    (by
      rintro ⟨f,g,t⟩
      refine ⟨⟨(0,0,‖f‖ + ‖g‖ - t),rfl⟩,?_⟩
      change (0,0,‖f‖ + ‖g‖ - t) + (f,g,t) ∈ K
      rw [Prod.mk_add_mk,Prod.mk_add_mk,zero_add,zero_add,sub_add_cancel]
      exact ⟨by positivity, fun x ↦ ⟨(neg_le_neg (le_add_of_nonneg_right (norm_nonneg g))).trans
        (f.neg_norm_le_apply x), (g.apply_le_norm x).trans (le_add_of_nonneg_left (norm_nonneg f))⟩⟩)
  let P := G.comp (LinearMap.inl ℝ _ _)
  let N := -G.comp ((LinearMap.inr ℝ _ _).comp (LinearMap.inl ℝ _ _))
  refine ⟨.mk₀ P ?_, .mk₀ N ?_, fun f ↦ ?_⟩
  · intro f hf
    exact hG (f,0,0) ⟨le_rfl,fun x ↦ ⟨by simpa using hf x,le_rfl⟩⟩
  · intro f hf
    change 0 ≤ -G (0,f,0)
    rw [← map_neg]
    apply hG
    simp [K,show ∀ x, 0 ≤ f x from hf]
  · have h := hdiag ⟨(f,f,0), rfl⟩
    change G (f,f,0) = L f + ‖L‖ * 0 at h
    change L f = G (f,0,0) - -G (0,f,0)
    simpa [sub_neg_eq_add, ← map_add] using h.symm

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
