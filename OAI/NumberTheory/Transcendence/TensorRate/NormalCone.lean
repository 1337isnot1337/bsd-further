/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.DiagonalLaw
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Analysis.Convex.Hull

/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
Sources in OAI/LinearAlgebra/SpectralBooks:
GaussianTies WidthPartition ConvexPatch LocalPatch FlatPatch

Citations in source comments (e.g. “manuscript”) as in those originals.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.TensorRate

/-! # Uniqueness of projections of a finite set in a Gaussian direction -/

namespace DiagonalPrice

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

section

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem regular {x : E} (hx : x ≠ 0) : ∀ᵐ g ∂stdGaussian E, ⟪x, g⟫ ≠ 0 := by
  let L : StrongDual ℝ E := innerSL ℝ x
  have : NullSingletonClass ((stdGaussian E).map L) := by
    rw [IsGaussian.map_eq_gaussianReal]
    apply nullSingletonClass_gaussianReal
    rw [variance_dual_stdGaussian, ne_eq, Real.toNNReal_eq_zero, not_le]
    simpa only [L, innerSL_apply_norm] using sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hzero := measure_singleton (μ := (stdGaussian E).map L) (0 : ℝ)
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at hzero
  simp only [ae_iff, not_not]
  exact hzero

/-- Almost every Gaussian direction separates every pair in a finite point set. -/
theorem ae_no_ties (S : Finset E)
    : ∀ᵐ u ∂stdGaussian E, ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y := by
  apply (ae_ball_iff S.countable_toSet).2
  intro x _
  apply (ae_ball_iff S.countable_toSet).2
  intro y _
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ _ ↦ hxy
  have h : ∀ᵐ u ∂stdGaussian E, ⟪u, x⟫ ≠ ⟪u, y⟫ := by
    simpa only [← real_inner_comm (x - y), inner_sub_right, Ne, sub_eq_zero] using
      regular (sub_ne_zero.mpr hxy)
  filter_upwards [h] with u hu heq using False.elim (hu heq)

end

end DiagonalPrice

/-! # Splitting mean width over the maximizing sites

The normal cones cover all directions and have Gaussian-null pairwise overlaps.
This yields the sum of the marginal integrals at the end of the flat diagonal law.
-/

namespace DiagonalPrice

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translate the sites so that the specified vertex is the origin. -/
def centeredSites (S : Finset E) (v : E) : Finset E := S.image (· - v)

theorem mem_normalConeAtZero_centeredSites (S : Finset E) (v u : E)
    : u ∈ normalConeAtZero (centeredSites S v) ↔ ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := by
  simp [normalConeAtZero, centeredSites, inner_sub_right]

theorem sum_normalCone_indicators
    {S : Finset E} (h0 : 0 ∈ S) (u : E) (htie : ∀ x ∈ S, ∀ y ∈ S, ⟪u, x⟫ = ⟪u, y⟫ → x = y)
    : ∑ v ∈ S, (normalConeAtZero (centeredSites S v)).indicator (fun g ↦ max ⟪g, v⟫ 0) u
      = support S ⟨0, h0⟩ u := by
  obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup' (s := S) ⟨0, h0⟩ (fun x ↦ ⟪u, x⟫)
  change support S ⟨0, h0⟩ u = ⟪u, v⟫ at hmax
  have hu : ∀ w ∈ S, ⟪u, w⟫ ≤ ⟪u, v⟫ := fun w hw ↦ (S.le_sup' (fun x ↦ ⟪u, x⟫) hw).trans_eq hmax
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [Set.indicator_of_mem ((mem_normalConeAtZero_centeredSites S v u).mpr hu)]
    exact (max_eq_left ((support_nonneg_of_zero_mem h0 u).trans_eq hmax)).trans hmax.symm
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro h
    have hle := (mem_normalConeAtZero_centeredSites S w u).mp h v hv
    exact hne (htie w hw v hv (le_antisymm (hu w hw) hle))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/--
Summing over all original sites gives the width exactly when the origin is
among the sites. The Gaussian hyperplanes on which the maximizer ties are null.
-/
theorem sum_normalCone_marginals {S : Finset E} (h0 : 0 ∈ S)
    : ∑ v ∈ S, Real.sqrt (2 * Real.pi) *
        ∫ u in normalConeAtZero (centeredSites S v), max ⟪u, v⟫ 0 ∂stdGaussian E
      = meanWidth S ⟨0, h0⟩ := by
  rw [← Finset.mul_sum]
  unfold meanWidth
  congr 1
  simp_rw [← integral_indicator (measurableSet_normalConeAtZero _)]
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((ae_no_ties S).mono fun u hu ↦ sum_normalCone_indicators h0 u hu)
  · intro v _
    exact ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const (𝕜 := ℝ) v
      |>.sup (integrable_const 0)).indicator (measurableSet_normalConeAtZero _)

end

end

end DiagonalPrice

/-! # Recovering a convex dilation profile from its one-sided slopes -/

namespace DiagonalPrice

open Set Filter
open scoped Topology

/--
For a convex price the tangent at zero bounds every secant from below.
If it also bounds them from above in the interior, continuity gives the endpoint.
-/
private theorem price_eq_of_secant_le
    {f : ℝ → ℝ} {W : ℝ} (hconv : ConvexOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1))
    (hzero : f 0 = 0) (htangent : Tendsto (fun h ↦ f h / h) (𝓝[>] 0) (𝓝 W))
    (hupper : ∀ t ∈ Ioo 0 1, f t / t ≤ W) :
    f 1 = W := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have hline : EqOn f (fun t ↦ W * t) (Ioo 0 1) := by
    intro t ht
    suffices f t / t = W from (div_eq_iff ht.1.ne').mp this
    refine le_antisymm (hupper t ht) ?_
    apply le_of_tendsto htangent
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds ht.1).filter_mono
      nhdsWithin_le_nhds] with h (hh : 0 < h) hlt
    simpa [hzero] using hconv.secant_mono_aux2 h₀ (Ioo_subset_Icc_self ht) hh hlt
  have hclosed :=
    hline.of_subset_closure hcont (continuous_const.mul continuous_id).continuousOn
      Ioo_subset_Icc_self (by rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)])
  simpa using hclosed (right_mem_Icc.mpr zero_le_one)

end DiagonalPrice

/-!
# Local comparison at a site of a convex Euclidean patch

To estimate the increment when a new site separates from an old one, shrink
the configuration about the old site. The contracted points lie in its convex
hull. On dividing by the step size, the prices of the contracted configurations
converge to the tangent mean widths. Taking the dilation to infinity isolates
the directions that support the original site.
-/

namespace DiagonalPrice

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/--
Normalized prices of translated and contracted finite configurations have
the specified Gaussian mean width as their tangent price at `y`.
-/
def HasTangentMeanWidth (δ : Finset E → ℝ) (y : E) : Prop :=
  ∀ (U : Finset E) (hU : U.Nonempty),
    Tendsto (fun h : ℝ ↦ δ (U.image (fun w ↦ y + h • w)) / h) (𝓝[>] 0) (𝓝 (meanWidth U hU))

variable
  (δ : Finset E → ℝ)
  (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T) (hsub : IntersectingSubmodular δ)
  {S : Finset E} (hhull : ∀ T : Finset E, (T : Set E) ⊆ convexHull ℝ (S : Set E) → δ (S ∪ T) = δ S)

include hmono hsub hhull

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The patch centered at y is inside the hull when h M ≤ 1.
Submodularity then bounds the insertion price by the price at this smaller patch. -/
private theorem price_increment_le_dilated
    {y : E} (hy : y ∈ S) (v : E) {M h : ℝ} (hM : 0 < M) (hh : 0 < h) (hsmall : h * M ≤ 1) :
    let U := (centeredSites S y).image (M • ·)
    let P := U.image (fun w ↦ y + h • w)
    δ (insert (y + h • v) S) - δ S ≤ δ (insert (y + h • v) P) - δ P := by
  let U := (centeredSites S y).image (M • ·)
  have hU : U.Nonempty := (Finset.Nonempty.image (⟨y, hy⟩ : S.Nonempty) _).image _
  let P := U.image (fun w ↦ y + h • w)
  have hPS : (P : Set E) ⊆ convexHull ℝ (S : Set E) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    rw [smul_smul]
    apply segment_subset_convexHull (s := (S : Set E)) hy ha
    rw [segment_eq_image']
    exact Set.mem_image_of_mem _ ⟨mul_nonneg hh.le hM.le, hsmall⟩
  exact price_increment_le_of_hull_patch δ hmono hsub hhull (hU.image _) hPS (y + h • v)

end

end

end DiagonalPrice

/-! # Passing from interior tangent prices to the price of a Euclidean patch

At a positive dilation, the marginal bound at each occupied site involves its
normal cone. These cones partition the Gaussian directions up to null sets.
-/

namespace DiagonalPrice

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Dilation about the origin preserves the normal cone at the corresponding site. -/
theorem normalConeAtZero_centeredSites_smul (S : Finset E) (v : E) {t : ℝ} (ht : 0 < t)
    : normalConeAtZero (centeredSites (S.image (t • ·)) (t • v))
      = normalConeAtZero (centeredSites S v) := by
  ext u
  simp [mem_normalConeAtZero_centeredSites, real_inner_smul_right, ht]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/--
The patch reduction of the flat diagonal law. Translate a relative interior
site to the origin and include it in `S`. The tangent hypothesis is used only at
strictly interior dilations of its vertices. The hull condition concerns the
dilated configurations inside the given patch.
-/
theorem flatDiagonalLaw_of_tangentMeanWidth
    (δ : Finset E → ℝ) (hmono : Monotone δ) (hsub : IntersectingSubmodular δ)
    {S : Finset E} (h0 : 0 ∈ S)
    (hzero : δ {0} = 0)
    (hhull : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ T : Finset E,
      (T : Set E) ⊆ convexHull ℝ (S.image (t • ·) : Set E)
        → δ (S.image (t • ·) ∪ T) = δ (S.image (t • ·)))
    (hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ δ (S.image (t • ·))))
    (hcont : ContinuousOn (fun t : ℝ ↦ δ (S.image (t • ·))) (Icc 0 1))
    (htan : ∀ t ∈ Ico (0 : ℝ) 1, ∀ v ∈ S, HasTangentMeanWidth δ (t • v))
    : δ S = meanWidth S ⟨0, h0⟩ := by
  have hS : S.Nonempty := ⟨0, h0⟩
  have htan₀ : HasTangentMeanWidth δ 0 := by simpa using htan 0 ⟨le_rfl, zero_lt_one⟩ 0 h0
  have hstart : δ (S.image ((0 : ℝ) • ·)) = 0 := by simpa [Finset.image_const hS] using hzero
  suffices δ (S.image ((1 : ℝ) • ·)) = meanWidth S hS by simpa using this
  refine price_eq_of_secant_le hconv hcont hstart (by simpa using htan₀ S hS) ?_
  intro t ht
  let K := S.image (t • ·)
  have hK : K.Nonempty := hS.image _
  let patch (M : ℝ) (v : E) := (centeredSites K (t • v)).image (M • ·)
  have hpatch (M : ℝ) (v : E) : (patch M v).Nonempty := (hK.image _).image _
  -- As M grows, only directions normal to each site contribute.
  -- Summing these contributions recovers the width.
  have widths : Tendsto (fun M ↦ ∑ v ∈ S,
      (meanWidth (insert v (patch M v)) (Finset.insert_nonempty _ _) -
        meanWidth (patch M v) (hpatch M v))) atTop (𝓝 (meanWidth S hS)) := by
    rw [← sum_normalCone_marginals h0]
    apply tendsto_finsetSum
    intro v hv
    have hz : 0 ∈ centeredSites K (t • v) :=
      Finset.mem_image.mpr ⟨t • v, Finset.mem_image_of_mem _ hv, sub_self _⟩
    simpa only [patch, K, normalConeAtZero_centeredSites_smul S v ht.1] using
      tendsto_meanWidth_insert_smul_sub hz v
  refine ge_of_tendsto widths ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  -- At fixed M shrink all patches together and take their tangent prices.
  let price (h : ℝ) (v : E) (T : Finset E) := δ (T.image (fun w ↦ t • v + h • w)) / h
  have prices : Tendsto (fun h ↦ ∑ v ∈ S,
      (price h v (insert v (patch M v)) - price h v (patch M v))) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ v ∈ S, (meanWidth (insert v (patch M v)) (Finset.insert_nonempty _ _) -
        meanWidth (patch M v) (hpatch M v)))) := by
    apply tendsto_finsetSum
    intro v hv
    have tan := htan t ⟨ht.1.le, ht.2⟩ v hv
    exact (tan _ (Finset.insert_nonempty _ _)).sub (tan _ (hpatch M v))
  refine ge_of_tendsto prices ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2), Ioo_mem_nhdsGT (one_div_pos.mpr hM)]
    with h hh hsize
  -- A secant from zero is no steeper than the next secant. Compare
  -- the latter to the sum of insertion prices before taking either limit.
  have hend : t + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
  have slope := hconv.slope_mono_adjacent (left_mem_Icc.mpr zero_le_one)
    hend ht.1 (lt_add_of_pos_right _ hh.1)
  rw [hstart, sub_zero, sub_zero, add_sub_cancel_left] at slope
  refine slope.trans ?_
  have tips := conditioning_image_le hmono hsub hK S ((t + h) • ·)
  refine (div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr tips) hh.1.le).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  simp only [price, Finset.image_insert, ← sub_div, add_smul]
  exact div_le_div_of_nonneg_right
    (price_increment_le_dilated δ (fun _ _ _ h ↦ hmono h) hsub (hhull t ht)
      (Finset.mem_image_of_mem (t • ·) hv) v hM hh.1 ((lt_div_iff₀ hM).mp hsize.2).le) hh.1.le

end

end

end DiagonalPrice

end OAI.NumberTheory.Transcendence.TensorRate
