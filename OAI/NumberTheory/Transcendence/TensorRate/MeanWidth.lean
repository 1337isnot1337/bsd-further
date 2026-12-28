/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.Width
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import OAI.NumberTheory.Transcendence.Shared.GaussianAbsolute

/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
OAI/LinearAlgebra/SpectralBooks/{Width,TriangleWidth,MinkowskiSupport}.lean
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.TensorRate

/-! # Support functions of finite Euclidean configurations -/

namespace DiagonalPrice

noncomputable section

open MeasureTheory ProbabilityTheory Metric
open scoped RealInnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of a finite nonempty set of sites. -/
def support (S : Finset E) (hS : S.Nonempty) (u : E) : ℝ := S.sup' hS (fun x ↦ ⟪u, x⟫)

theorem support_smul [DecidableEq E] (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a)
    : support (S.image (a • ·)) (hS.image _) u = a * support S hS u := by
  unfold support
  rw [Finset.sup'_image]
  simpa only [Function.comp_apply, real_inner_smul_right] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha)
      (f := fun x ↦ ⟪u, x⟫)).symm

/-- Support functions add under Minkowski addition of finite configurations. -/
theorem support_add [DecidableEq E] (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty) (u : E)
    : support (S + T) (hS.add hT) u = support S hS u + support T hT u := by
  unfold support
  -- The two summands of the projection can be maximized independently.
  change (Finset.image₂ (· + ·) S T).sup' (hS.add hT) (fun x ↦ ⟪u, x⟫) = _
  rw [Finset.sup'_image₂_left, Finset.sup'_add]
  simp only [inner_add_right, Finset.add_sup']

/-- Support function restricted to the unit sphere, with its uniform topology. -/
def sphereSupport (S : Finset E) (hS : S.Nonempty) : C(sphere (0 : E) 1, ℝ) where
  toFun u := support S hS u
  continuous_toFun :=
    Continuous.finset_sup'_apply hS (fun _ _ ↦ continuous_subtype_val.inner continuous_const)

/-- The continuous functions generating the triangle approximation space. -/
def triangleSupports (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq E]
    : Set C(sphere (0 : E) 1, ℝ) :=
  {f | ∃ a b c : E, f = sphereSupport {a, b, c} (Finset.insert_nonempty _ _)}

theorem sphereSupport_add [DecidableEq E] (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty)
    : sphereSupport (S + T) (hS.add hT) = sphereSupport S hS + sphereSupport T hT := by
  ext u
  exact support_add S T hS hT u

theorem support_smul_direction (S : Finset E) (hS : S.Nonempty) (u : E) {a : ℝ} (ha : 0 ≤ a)
    : support S hS (a • u) = a * support S hS u := by
  unfold support
  simpa only [real_inner_smul_left, Function.comp_def] using
    (Finset.apply_sup'_eq_sup'_comp hS (a * ·)
      (fun b c ↦ mul_max_of_nonneg b c ha)
      (f := fun x ↦ ⟪u, x⟫)).symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_support (S : Finset E) (hS : S.Nonempty)
    : Integrable (support S hS) (stdGaussian E) := by
  have heq : support S hS = S.sup' hS (fun x u ↦ ⟪u, x⟫) := by
    funext u
    exact (Finset.sup'_apply hS (fun (x u : E) ↦ ⟪u, x⟫) u).symm
  rw [heq]
  refine Finset.sup'_induction hS _
    (p := fun f : E → ℝ ↦ Integrable f (stdGaussian E))
    (fun _ hf _ hg ↦ hf.sup hg)
    (fun x _ ↦ ?_)
  exact (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const x

theorem normalized_integral_abs_inner (x : E)
    : Real.sqrt (2 * Real.pi) * ∫ u, |⟪u, x⟫| ∂(stdGaussian E) = 2 * ‖x‖ := by
  let L := innerSL ℝ x
  have hmap : (stdGaussian E).map L = (gaussianReal 0 1).map (‖x‖ * ·) := by
    rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    simp [L, Real.toNNReal_of_nonneg (sq_nonneg ‖x‖)]
  have hi : (∫ u, |⟪u, x⟫| ∂(stdGaussian E)) = ‖x‖ * ∫ t : ℝ, |t| ∂(gaussianReal 0 1) := by
    calc
      _ = ∫ t : ℝ, |t| ∂((stdGaussian E).map L) := by
        rw [integral_map L.continuous.aemeasurable (by fun_prop)]
        simp only [L, innerSL_apply_apply, real_inner_comm x]
      _ = ∫ t : ℝ, |‖x‖ * t| ∂(gaussianReal 0 1) := by
        rw [hmap, integral_map (by fun_prop) (by fun_prop)]
      _ = _ := by simp [abs_mul, integral_const_mul]
  rw [hi, mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

end

end DiagonalPrice

/-!
# Mean width of a finite Euclidean configuration

The Gaussian normalization gives a segment its length. On nonempty configurations the
mean width integrates the support function, so it inherits the rules for supports.
-/

open MeasureTheory ProbabilityTheory Metric Filter DiagonalPrice
open scoped RealInnerProductSpace Pointwise

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a nonempty configuration, the mean width integrates the support function. -/
theorem width_eq [MeasurableSpace E] [BorelSpace E] {S : Finset E} (hS : S.Nonempty)
    : width S = Real.sqrt (2 * Real.pi) * ∫ u, support S hS u ∂stdGaussian E := by
  rw [BorelSpace.measurable_eq (α := E)]
  exact dite_eq_left hS

@[simp]
theorem width_empty : width (∅ : Finset E) = 0 := dite_eq_right Finset.not_nonempty_empty

private theorem twice_range_of_three (a b c : ℝ)
    : 2 * (max a (max b c) + max (-a) (max (-b) (-c))) = |a - b| + |b - c| + |c - a| := by
  grind [abs_eq_max_neg]

private theorem integral_precomp_neg [MeasurableSpace E] [BorelSpace E] (f : E → ℝ)
    (hf : AEStronglyMeasurable f (stdGaussian E))
    : (∫ u, f (-u) ∂(stdGaussian E)) = ∫ u, f u ∂(stdGaussian E) := by
  let e : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have he := stdGaussian_map e
  calc
    _ = ∫ u, f u ∂((stdGaussian E).map e) :=
      (integral_map e.continuous.aemeasurable (by simpa only [he] using hf)).symm
    _ = _ := by rw [he]

/--
The Gaussian mean width of three vertices equals their half-perimeter, allowing
repeated or collinear vertices.
-/
theorem width_triangle [DecidableEq E] (a b c : E)
    : width {a, b, c} = (dist a b + dist b c + dist c a) / 2 := by
  borelize E
  let f (u : E) := max ⟪u, a⟫ (max ⟪u, b⟫ ⟪u, c⟫)
  have hproj (v : E) : Integrable (fun u : E ↦ ⟪u, v⟫) (stdGaussian E) :=
    (IsGaussian.integrable_fun_id (μ := stdGaussian E)).inner_const v
  have hf : Integrable f (stdGaussian E) := (hproj a).sup ((hproj b).sup (hproj c))
  have hf' : Integrable (fun u ↦ f (-u)) (stdGaussian E) := by
    simp only [f, inner_neg_left]
    exact (hproj a).neg.sup ((hproj b).neg.sup (hproj c).neg)
  have hwidth (u : E) : 2 * (f u + f (-u)) = |⟪u, a - b⟫| + |⟪u, b - c⟫| + |⟪u, c - a⟫| := by
    simpa only [f, inner_neg_left, inner_sub_right] using twice_range_of_three ⟪u, a⟫ ⟪u, b⟫ ⟪u, c⟫
  have heq := congrArg (fun g : E → ℝ ↦ ∫ u, g u ∂(stdGaussian E)) (funext hwidth)
  rw [integral_const_mul, integral_add hf hf', integral_precomp_neg f hf.aestronglyMeasurable,
      integral_add ((hproj (a - b)).abs.fun_add (hproj (b - c)).abs) (hproj (c - a)).abs,
      integral_add (hproj (a - b)).abs (hproj (b - c)).abs]
    at heq
  have hs : support {a, b, c} (Finset.insert_nonempty _ _) = f := by
    funext u
    simp only [support, Finset.sup'_insert (Finset.insert_nonempty _ _),
      Finset.sup'_insert (Finset.singleton_nonempty _), Finset.sup'_singleton, f]
  rw [width_eq (Finset.insert_nonempty _ _), hs]
  simp only [dist_eq_norm]
  linarith only [congrArg (Real.sqrt (2 * Real.pi) * ·) heq,
    normalized_integral_abs_inner (a - b), normalized_integral_abs_inner (b - c),
    normalized_integral_abs_inner (c - a)]

/-- A segment has normalized mean width equal to its length. -/
theorem width_pair [DecidableEq E] (a b : E) : width {a, b} = dist a b := by
  simpa [dist_comm b a] using width_triangle a b b

@[simp]
theorem width_singleton (a : E) : width {a} = 0 := by
  classical
  simpa using width_pair a a

theorem width_add [DecidableEq E] {S T : Finset E} (hS : S.Nonempty) (hT : T.Nonempty)
    : width (S + T) = width S + width T := by
  borelize E
  simp only [width_eq (hS.add hT), width_eq hS, width_eq hT, support_add S T hS hT,
    integral_add (integrable_support S hS) (integrable_support T hT), mul_add]

/-- Uniform error on unit directions bounds the error in Gaussian mean width. -/
theorem abs_width_sub_le [MeasurableSpace E] [BorelSpace E]
    (S T : Finset E) (hS : S.Nonempty) (hT : T.Nonempty)
    {ε : ℝ} (hclose : ∀ u ∈ sphere (0 : E) 1, |support S hS u - support T hT u| ≤ ε)
    : |width S - width T|
      ≤ (Real.sqrt (2 * Real.pi) * ∫ u : E, ‖u‖ ∂stdGaussian E) * ε := by
  have pointwise (u : E) : |support S hS u - support T hT u| ≤ ε * ‖u‖ := by
    by_cases hu : u = 0
    · simp [hu, support]
    let w := NormedSpace.normalize u
    have hw : w ∈ sphere (0 : E) 1 := by simp [w, NormedSpace.norm_normalize hu]
    have heq : ‖u‖ • w = u := NormedSpace.norm_smul_normalize u
    calc
      _ = ‖u‖ * |support S hS w - support T hT w| := by
        conv_lhs => rw [← heq]
        rw [support_smul_direction _ _ _ (norm_nonneg u),
          support_smul_direction _ _ _ (norm_nonneg u), ← mul_sub, abs_mul, abs_norm]
      _ ≤ ε * ‖u‖ :=
        (mul_le_mul_of_nonneg_left (hclose w hw) (norm_nonneg u)).trans_eq (mul_comm _ _)
  have integralBound :=
    norm_integral_le_of_norm_le
      (f := fun u ↦ support S hS u - support T hT u)
      ((IsGaussian.integrable_fun_id (μ := stdGaussian E)).norm.const_mul ε)
      (Eventually.of_forall pointwise)
  simp only [Real.norm_eq_abs, integral_const_mul] at integralBound
  rw [width_eq hS, width_eq hT, ← mul_sub,
    ← integral_sub (integrable_support S hS) (integrable_support T hT), abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left integralBound (Real.sqrt_nonneg _)).trans_eq (by ring)

variable {S T : Finset E}

theorem width_le_support (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ g, support S hs g ≤ support T ht g)
    : width S ≤ width T := by
  borelize E
  rw [width_eq hs, width_eq ht]
  exact mul_le_mul_of_nonneg_left (integral_mono (integrable_support ..) (integrable_support ..) h)
    (Real.sqrt_nonneg _)

private theorem width_le (hs : S.Nonempty) (h : S ⊆ T) : width S ≤ width T :=
  width_le_support hs (hs.mono h) fun _ => Finset.sup'_le _ _ fun _ hx => Finset.le_sup' _ (h hx)

theorem width_nonneg (S : Finset E) : 0 ≤ width S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact le_of_eq width_empty.symm
  · rw [← width_singleton a]
    exact width_le (Finset.singleton_nonempty _) (Finset.singleton_subset_iff.mpr ha)

theorem width_mono (h : S ⊆ T) : width S ≤ width T := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · rw [width_empty]
    exact width_nonneg T
  · exact width_le hs h

theorem width_translate [DecidableEq E] (S : Finset E) (a : E)
    : width (S.image (a + ·)) = width S := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  rw [show S.image (a + ·) = {a} + S by
      ext; simp only [Finset.mem_image, Finset.mem_add, Finset.mem_singleton, exists_eq_left],
    width_add (Finset.singleton_nonempty _) hs, width_singleton, zero_add]

end OAI.NumberTheory.Transcendence.TensorRate
