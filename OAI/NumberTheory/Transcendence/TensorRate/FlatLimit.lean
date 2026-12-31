/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.Homogeneity
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The flat law without a scaling hypothesis

Joint convexity makes the price per unit scale increase along each ray.
The prices at both ends of the ray are homogeneous. The homogeneous flat
law identifies both with mean width, which determines the price at scale one.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.DiagonalPrice

open Filter Topology
open scoped Classical

private abbrev Scale := {t : ℝ // 0 < t}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def normalized (δ : Finset E → ℝ) (t : Scale) (S : Finset E) : ℝ :=
  δ (S.image (t.val • ·)) / t.val

/-- The properties preserved by normalization at every positive scale. -/
private structure FlatBounds (δ : Finset E → ℝ) : Prop where
  joint : JointlyConvexPrice δ
  mono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T
  submod : IntersectingSubmodular δ
  pair : ∀ x y : E, δ {x, y} = dist x y
  triangle : ∀ x y z : E, δ {x, y, z} ≤ (dist x y + dist y z + dist z x) / 2

variable {δ : Finset E → ℝ}

private theorem FlatBounds.normalize (h : FlatBounds δ) (t : Scale) :
    FlatBounds (normalized δ t) where
  joint := by
    intro P hP a b ha hb hab
    have hc := h.joint _ (hP.image fun p ↦ (t.val • p.1, t.val • p.2)) a b ha hb hab
    unfold normalized
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    apply div_le_div_of_nonneg_right _ t.property.le
    simpa only [Finset.image_image, Function.comp_def, smul_add, smul_comm t.val a,
      smul_comm t.val b] using hc
  mono := by
    intro S T hS hST
    exact div_le_div_of_nonneg_right
      (h.mono (hS.image _) (Finset.image_subset_image hST)) t.property.le
  submod := by
    intro A B hAB
    have inj : Function.Injective ((t.val • ·) : E → E) :=
      smul_right_injective E t.property.ne'
    have hmeet := hAB.image (t.val • ·)
    rw [Finset.image_inter _ _ inj] at hmeet
    unfold normalized
    rw [← add_div, ← add_div, Finset.image_union, Finset.image_inter _ _ inj]
    exact div_le_div_of_nonneg_right (h.submod hmeet) t.property.le
  pair := by
    intro x y
    rw [normalized, Finset.image_insert, Finset.image_singleton, h.pair, dist_smul₀,
      Real.norm_of_nonneg t.property.le, mul_div_cancel_left₀ _ t.property.ne']
  triangle := by
    intro x y z
    rw [normalized, Finset.image_insert, Finset.image_insert, Finset.image_singleton,
      div_le_iff₀' t.property]
    have ht := h.triangle (t.val • x) (t.val • y) (t.val • z)
    simpa only [dist_smul₀, Real.norm_of_nonneg t.property.le, ← mul_add, mul_div_assoc] using ht

private theorem FlatBounds.singleton (h : FlatBounds δ) (x : E) : δ {x} = 0 := by
  simpa using h.pair x x

/-- Insert the origin first. Each new site then costs at most its distance to the origin. -/
private theorem FlatBounds.bounds (h : FlatBounds δ) (S : Finset E) (hS : S.Nonempty) :
    0 ≤ δ S ∧ δ S ≤ ∑ x ∈ S, ‖x‖ := by
  constructor
  · obtain ⟨x, hx⟩ := hS
    rw [← h.singleton x]
    exact h.mono (Finset.singleton_nonempty x) (Finset.singleton_subset_iff.mpr hx)
  · apply (h.mono hS (Finset.subset_insert 0 S)).trans
    clear hS
    induction S using Finset.induction_on with
    | empty => simp [h.singleton]
    | @insert x S hx ih =>
      have inc := price_increment_le_of_subset δ h.mono h.submod
        (Finset.singleton_nonempty 0) (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 0 S)) x
      rw [h.pair, h.singleton, dist_zero_right, sub_zero, sub_le_iff_le_add] at inc
      rw [Finset.insert_comm, Finset.sum_insert hx]
      exact inc.trans (add_le_add le_rfl ih)

/-- Compare two dilations by interpolating between the larger one and the origin. -/
private theorem FlatBounds.monotone (h : FlatBounds δ) (S : Finset E) (hS : S.Nonempty) :
    Monotone (fun t ↦ normalized δ t S) := by
  intro s t hst
  have hr := div_pos s.property t.property
  have hle := (div_le_one t.property).mpr (show s.val ≤ t.val from hst)
  have hc := h.joint _ (hS.image fun x ↦ ((0 : E), t.val • x))
    (1 - s.val / t.val) (s.val / t.val) (sub_nonneg.mpr hle) hr.le (sub_add_cancel _ _)
  simp only [Finset.image_image, Function.comp_def, smul_zero, zero_add, smul_smul,
    div_mul_cancel₀ _ t.property.ne', Finset.image_const hS, h.singleton, mul_zero] at hc
  unfold normalized
  rw [div_le_iff₀' s.property, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact hc

variable [FiniteDimensional ℝ E]

/-- At either end, multiplying the scale by a fixed positive number preserves the limit.
This supplies the scaling hypothesis of the homogeneous flat law. -/
private theorem FlatBounds.limit_eq_width (h : FlatBounds δ)
    (l : Filter Scale) [l.NeBot] (hmul : ∀ r : Scale, Tendsto (· * r) l l)
    (D : Finset E → ℝ)
    (lim : ∀ A : Finset E, A.Nonempty → Tendsto (fun t ↦ normalized δ t A) l (𝓝 (D A)))
    (S : Finset E) (hS : S.Nonempty) : D S = width S := by
  refine homogeneousFlatLaw_of_triangle_le D ?_ ?_ ?_ ?_ ?_ ?_ S hS
  · intro P hP a b ha hb hab
    exact le_of_tendsto_of_tendsto' (lim _ (hP.image _))
      (((lim _ (hP.image _)).const_mul a).add ((lim _ (hP.image _)).const_mul b))
      (fun t ↦ (h.normalize t).joint P hP a b ha hb hab)
  · intro A B hA hAB
    exact le_of_tendsto_of_tendsto' (lim A hA) (lim B (hA.mono hAB))
      (fun t ↦ (h.normalize t).mono hA hAB)
  · intro A B hAB
    have hA := hAB.mono Finset.inter_subset_left
    have hB := hAB.mono Finset.inter_subset_right
    exact le_of_tendsto_of_tendsto'
      ((lim _ (hA.mono Finset.subset_union_left)).add (lim _ hAB))
      ((lim A hA).add (lim B hB)) (fun t ↦ (h.normalize t).submod hAB)
  · intro A hA r hr
    have shifted := ((lim A hA).comp (hmul ⟨r, hr⟩)).const_mul r
    apply tendsto_nhds_unique (lim _ (hA.image _))
    apply shifted.congr
    intro t
    simp only [Function.comp_apply, normalized, Finset.image_image, Function.comp_def,
      smul_smul, Positive.val_mul]
    rw [← mul_div_assoc, mul_comm t.val r, mul_div_mul_left _ _ hr.ne']
  · intro x y
    apply tendsto_nhds_unique (lim _ (Finset.insert_nonempty _ _))
    exact tendsto_const_nhds.congr fun t ↦ ((h.normalize t).pair x y).symm
  · intro x y z
    exact le_of_tendsto' (lim _ (Finset.insert_nonempty _ _))
      (fun t ↦ (h.normalize t).triangle x y z)

/-- The pair lower bound and triangle upper bound force normalized Gaussian mean width
on every nonempty configuration. No homogeneity assumption is needed. -/
public theorem flatLaw_of_triangle_le
    (δ : Finset E → ℝ) (hj : JointlyConvexPrice δ)
    (hm : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hs : IntersectingSubmodular δ)
    (hp : ∀ x y : E, dist x y ≤ δ {x, y})
    (ht : ∀ x y z : E, δ {x, y, z} ≤ (dist x y + dist y z + dist z x) / 2)
    (S : Finset E) (hS : S.Nonempty) : δ S = width S := by
  have pair (x y : E) : δ {x, y} = dist x y := by
    apply le_antisymm _ (hp x y)
    simpa [dist_comm y x, add_self_div_two] using ht x y y
  have h : FlatBounds δ := ⟨hj, hm, hs, pair, ht⟩
  let rate (A : Finset E) (t : Scale) := normalized δ t A
  have upper (A : Finset E) (hA : A.Nonempty) : BddAbove (Set.range (rate A)) :=
    ⟨∑ x ∈ A, ‖x‖, by
      rintro _ ⟨t, rfl⟩
      exact ((h.normalize t).bounds A hA).2⟩
  have lower (A : Finset E) (hA : A.Nonempty) : BddBelow (Set.range (rate A)) :=
    ⟨0, by
      rintro _ ⟨t, rfl⟩
      exact ((h.normalize t).bounds A hA).1⟩
  have top := h.limit_eq_width atTop
    (fun r ↦ tendsto_atTop_mul_const_right atTop r tendsto_id)
    (fun A ↦ ⨆ t, rate A t)
    (fun A hA ↦ tendsto_atTop_ciSup (h.monotone A hA) (upper A hA)) S hS
  have bot := h.limit_eq_width atBot
    (fun r ↦ tendsto_atBot_mul_const_right atBot r tendsto_id)
    (fun A ↦ ⨅ t, rate A t)
    (fun A hA ↦ tendsto_atBot_ciInf (h.monotone A hA) (lower A hA)) S hS
  have one : rate S 1 = δ S := by simp [rate, normalized]
  rw [← one]
  exact le_antisymm ((le_ciSup (upper S hS) 1).trans_eq top)
    (bot.symm.trans_le (ciInf_le (lower S hS) 1))

end OAI.NumberTheory.Transcendence.TensorRate.DiagonalPrice
