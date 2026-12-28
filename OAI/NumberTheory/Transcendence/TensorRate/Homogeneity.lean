/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.DiagonalLaw
import OAI.NumberTheory.BSD.RADCOM.Midpoint
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
import OAI.NumberTheory.Transcendence.TensorRate.FlatDiagonal
import OAI.NumberTheory.RankCircuits.Bose.Linearize
import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Sphere

/-
Modified port from OpenAI's November release,
openai/math 231fff3d84657fd4e36282e32c099d048bbe6b68,
under the Apache License 2.0; see LICENSE.
Sources in OAI/LinearAlgebra/SpectralBooks:
PatchHull SegmentAdditivity TriangleAdditivity PriceContinuity MinkowskiDensity

Citations in source comments (e.g. “manuscript”) as in those originals.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.TensorRate

/-! # Adding a segment to a polytope

Take a copy of the vertex set and its translate. Gluing two such pairs
along their common translate doubles the displacement. Any shortfall in
the price increase would double too, but the two endpoints bound it.
-/

namespace DiagonalPrice

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

variable [NormedSpace ℝ E]

/-- Moving one extra site gives a convex price sublevel set. -/
private theorem price_union_of_subset_convexHull {δ : Finset E → ℝ}
    (hj : JointlyConvexPrice δ)
    (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (S T : Finset E) (hS : S.Nonempty) (hT : (T : Set E) ⊆ convexHull ℝ (S : Set E)) :
    δ (S ∪ T) = δ S := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert z T hz ih =>
    rw [Finset.union_insert, ← ih (fun _ hy ↦ hT (Finset.mem_insert_of_mem hy))]
    let U := S ∪ T
    let L := {w : E | δ (insert w U) ≤ δ U}
    have hSL : (S : Set E) ⊆ L := fun x hx ↦ by
      simp [L, Finset.insert_eq_of_mem (show x ∈ U from Finset.mem_union_left T hx)]
    refine le_antisymm ?_ (hmono (hS.mono Finset.subset_union_left) (Finset.subset_insert ..))
    suffices hCL : Convex ℝ L from convexHull_min hSL hCL (hT (Finset.mem_insert_self z T))
    intro x hx y hy a b ha hb hab
    let P := U.image (fun s ↦ (s, s))
    have h := hj (insert (x, y) P) (Finset.insert_nonempty _ _) a b ha hb hab
    have hid (s : E) : a • s + b • s = s := by rw [← add_smul, hab, one_smul]
    simp [P, Finset.image_image, Function.comp_def, hid] at h
    change δ (insert (a • x + b • y) U) ≤ δ U
    calc
      _ ≤ a * δ (insert x U) + b * δ (insert y U) := h
      _ ≤ a * δ U + b * δ U :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

/--
For a translation-invariant, monotone, intersecting-submodular price which is
subadditive for Minkowski addition and agrees with distance on pairs, adding
a segment of displacement `v` increases the price by exactly `‖v‖`.
-/
theorem price_add_segment
    (δ : Finset E → ℝ) (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (htrans : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {v}) = δ S)
    (hsubmod : IntersectingSubmodular δ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hpair : ∀ x y : E, δ {x, y} = dist x y)
    (S : Finset E) (hS : S.Nonempty)
    (v : E) :
    δ (S + {0, v}) = δ S + ‖v‖ := by
  have hseg : S + {0, v} = S ∪ (S + {v}) := by
    rw [show ({0, v} : Finset E) = {0} ∪ {v} by simp, Finset.add_union]
    change S + 0 ∪ (S + {v}) = _
    rw [add_zero]
  apply le_antisymm
  · simpa [hpair] using hsubadd S {0, v} hS (Finset.insert_nonempty _ _)
  rw [hseg]
  let A (w : E) := S ∪ (S + {w})
  let gap (w : E) := δ S + ‖w‖ - δ (A w)
  refine sub_nonpos.mp (BSD.RADCOM.le_of_double (P := fun _ : E => True)
    (f := gap) (B := δ S) (x := v) ?_ ?_ trivial)
  · intro w _
    -- The two endpoints alone cost ‖w‖.
    obtain ⟨x, hx⟩ := hS
    have pair : ({x, x + w} : Finset E) ⊆ A w :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hx,
        Finset.singleton_subset_iff.mpr (Finset.mem_union_right _
          (Finset.add_mem_add hx (Finset.mem_singleton_self _)))⟩
    have lower := hmono (Finset.insert_nonempty _ _) pair
    rw [hpair, dist_eq_norm', add_sub_cancel_left] at lower
    unfold gap
    linarith only [lower]
  · intro w _
    refine ⟨w + w, trivial, ?_⟩
    -- The middle translate is counted twice. Keep only the two outer copies.
    have mid : S + {w} ⊆ A w ∩ (A w + {w}) :=
      Finset.subset_inter Finset.subset_union_right
        (Finset.add_subset_add_right Finset.subset_union_left)
    have outer : A (w + w) ⊆ A w ∪ (A w + {w}) := by
      unfold A
      rw [← Finset.singleton_add_singleton, ← add_assoc]
      exact Finset.union_subset_union Finset.subset_union_left
        (Finset.add_subset_add_right Finset.subset_union_right)
    have ne := hS.add (Finset.singleton_nonempty w)
    have glue := hsubmod (ne.mono mid)
    have middle := hmono ne mid
    have ends := hmono (hS.mono Finset.subset_union_left) outer
    rw [htrans (A w) (hS.mono Finset.subset_union_left)] at glue
    rw [htrans S hS] at middle
    have twice : ‖w + w‖ = 2 * ‖w‖ := by
      rw [← two_smul ℝ w, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    unfold gap
    linarith only [glue, middle, ends, twice]

end DiagonalPrice

/-! # Adding a triangle to a polytope

Adding a triangle and then its negative has the same effect as adding the
segments along its three oriented edges. Segment additivity and the planar
triangle law therefore force additivity upon just the first addition.
-/

namespace DiagonalPrice

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [DecidableEq E]

/--
Differences of triangle vertices are precisely the subset sums of the three
oriented edge vectors. The identity also holds for degenerate triangles.
-/
theorem triangle_add_neg_eq_segments (x y z : E)
    : ({x, y, z} : Finset E) + {-x, -y, -z}
      = ({0, y - x} : Finset E) + {0, z - y} + {0, x - z} := by
  ext t
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, zero_add, add_zero]
  simp only [or_and_right, exists_or, exists_eq_left']
  abel_nf
  tauto

/--
For a subadditive price with exact segment additivity and the half-perimeter
upper bound, adding a triangle costs exactly its half-perimeter.
-/
theorem price_add_triangle
    (δ : Finset E → ℝ)
    (hsubadd : ∀ (S T : Finset E), S.Nonempty → T.Nonempty → δ (S + T) ≤ δ S + δ T)
    (hsegment : ∀ (S : Finset E), S.Nonempty → ∀ v : E, δ (S + {0, v}) = δ S + ‖v‖)
    (htriangle : ∀ x y z : E, δ {x, y, z} ≤ (dist x y + dist y z + dist z x) / 2)
    (S : Finset E) (hS : S.Nonempty)
    (x y z : E)
    : δ (S + {x, y, z}) = δ S + (dist x y + dist y z + dist z x) / 2 := by
  let T : Finset E := {x, y, z}
  let U : Finset E := {-x, -y, -z}
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  have hsum : δ ((S + T) + U) = δ S + (dist x y + dist y z + dist z x) := by
    rw [add_assoc, triangle_add_neg_eq_segments, ← add_assoc, ← add_assoc]
    repeat rw [hsegment _ _ _]
    · simp only [dist_eq_norm']
      ring
    all_goals repeat first | apply Finset.Nonempty.add | exact Finset.insert_nonempty _ _ | exact hS
  have h₂ := hsubadd (S + T) U (hS.add hT) hU
  rw [hsum] at h₂
  have hpriceT := htriangle x y z
  have hpriceU := htriangle (-x) (-y) (-z)
  simp only [dist_neg_neg] at hpriceU
  exact le_antisymm ((hsubadd S T hS hT).trans (add_le_add_right hpriceT _))
    (by change _ ≤ δ (S + T); change δ U ≤ _ at hpriceU; linarith only [h₂, hpriceU])

end DiagonalPrice

/-! # Inclusion from support order

The price only needs to respect the order on support functions. We obtain this
from monotonicity on finite sets and invariance under adding interior or boundary points.
-/

namespace DiagonalPrice

noncomputable section

section

open scoped RealInnerProductSpace Classical Pointwise
open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem mem_hull_of_forall_unit
    (T : Finset E) (hT : T.Nonempty)
    (x : E) (h : ∀ u : E, ‖u‖ = 1 → ∃ y ∈ convexHull ℝ (T : Set E), ⟪u, x⟫ ≤ ⟪u, y⟫)
    : x ∈ convexHull ℝ (T : Set E) := by
  -- The closed convex hull is the intersection of the half-spaces containing it,
  -- so it suffices to test `x` against every continuous linear functional `f`.
  rw [← iInter_halfSpaces_eq (convex_convexHull ℝ _) (T.finite_toSet.isClosed_convexHull ℝ),
    Set.mem_iInter]
  intro f
  -- Write `f` as the inner product with a vector `w`.
  let w := (InnerProductSpace.toDual ℝ E).symm f
  have hw (y : E) : f y = ⟪w, y⟫ := InnerProductSpace.toDual_symm_apply.symm
  simp only [Set.mem_ofPred_eq, hw]
  rcases eq_or_ne w 0 with hw0 | hw0
  · -- The zero functional is tested by any vertex.
    obtain ⟨t, ht⟩ := hT
    exact ⟨t, subset_convexHull ℝ _ ht, by simp [hw0]⟩
  · -- Otherwise test against the unit vector in the direction of `w`.
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    obtain ⟨y, hy, hxy⟩ := h (‖w‖⁻¹ • w) (by simp [norm_smul, hpos.ne'])
    simp only [real_inner_smul_left] at hxy
    exact ⟨y, hy, le_of_mul_le_mul_left hxy (inv_pos.mpr hpos)⟩

private theorem price_le_of_support_le
    {δ : Finset E → ℝ} (hj : JointlyConvexPrice δ)
    (hm : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (P Q : Finset E) (hP : P.Nonempty) (hQ : Q.Nonempty)
    (h : sphereSupport P hP ≤ sphereSupport Q hQ) : δ P ≤ δ Q := by
  refine (hm hP (Finset.subset_union_right (s₁ := Q))).trans_eq
    (price_union_of_subset_convexHull hj hm Q P hQ ?_)
  intro x hx
  apply mem_hull_of_forall_unit _ hQ
  intro u hu
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_sup' hQ (fun y ↦ ⟪u, y⟫)
  refine ⟨y, subset_convexHull ℝ _ hy, ?_⟩
  exact (P.le_sup' (fun y ↦ ⟪u, y⟫) hx).trans
    ((h ⟨u, by simpa using hu⟩).trans_eq he)

end

end

end DiagonalPrice

/-! # From triangle additivity to the homogeneous flat diagonal law

The price of a fixed set `S` extends to a positive linear functional on the continuous
functions on the sphere that also returns the price of every triangle. This functional
is a measure. The mean width gives a second measure with the same triangle integrals.
Triangles determine the measure, so the price and the mean width agree on `S`.
-/

namespace DiagonalPrice

open Metric MeasureTheory
open scoped Pointwise Classical RealInnerProductSpace

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open OAI.NumberTheory.RankCircuits
open scoped CompactlySupported

/--
Take a price which respects the order on supports and grows by the mean width when a triangle
is added. Some finite measure on the sphere returns the width of every triangle and also the
price of the given set `S`.
-/
private theorem exists_measure_of_price [MeasurableSpace E] [BorelSpace E]
    (δ : Finset E → ℝ) (hzero : δ {0} = 0)
    (hadd : ∀ S : Finset E, S.Nonempty → ∀ a b c : E, δ (S + {a, b, c}) = δ S + width {a, b, c})
    (hmono : ∀ P Q : Finset E, ∀ hP : P.Nonempty, ∀ hQ : Q.Nonempty,
      sphereSupport P hP ≤ sphereSupport Q hQ → δ P ≤ δ Q)
    (S : Finset E) (hS : S.Nonempty)
    : ∃ μ : Measure (sphere (0 : E) 1), IsFiniteMeasure μ ∧
      (∀ a b c : E,
        ∫ u, sphereSupport {a, b, c} (Finset.insert_nonempty _ _) u ∂μ = width {a, b, c}) ∧
      ∫ u, sphereSupport S hS u ∂μ = δ S := by
  let φ (P : Finset E) (hP : P.Nonempty) : C_c(sphere (0 : E) 1, ℝ) :=
    ⟨sphereSupport P hP, HasCompactSupport.of_compactSpace _⟩
  let graph : Set (C_c(sphere (0 : E) 1, ℝ) × ℝ) :=
    {x | ∃ P : Finset E, ∃ hP : P.Nonempty, x = (φ P hP, δ P)}
  have h0 : 0 ∈ graph := by
    refine ⟨{0}, Finset.singleton_nonempty _, Prod.ext ?_ hzero.symm⟩
    ext u
    change 0 = support {(0 : E)} (Finset.singleton_nonempty _) u
    simp [support]
  have hx : (φ S hS, δ S) ∈ graph := ⟨S, hS, rfl⟩
  -- Adding any positive multiple of a triangle translates the graph by its
  -- support function and its width. No additivity for arbitrary sets is needed.
  have tri (a b c : E) :
      Bose.Extends graph (φ {a, b, c} (Finset.insert_nonempty _ _), width {a, b, c}) := by
    rintro _ ⟨P, hP, rfl⟩ r hr
    have hT : ({a, b, c} : Finset E).Nonempty := Finset.insert_nonempty _ _
    refine ⟨P + ({a, b, c} : Finset E).image (r • ·), hP.add (hT.image _), Prod.ext ?_ ?_⟩
    · ext u
      change support P hP u + r * support {a, b, c} hT u =
        support (P + ({a, b, c} : Finset E).image (r • ·)) (hP.add (hT.image _)) u
      rw [support_add _ _ hP (hT.image _), support_smul _ hT _ hr.le]
    · change δ P + r * width {a, b, c} = δ _
      have hw := width_smul r ({a, b, c} : Finset E)
      rw [abs_of_pos hr] at hw
      rw [← hw]
      simp only [Finset.image_insert, Finset.image_singleton, hadd P hP]
  obtain ⟨μ, _, value, values⟩ := Bose.representing h0 hx
    (by
      rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ h
      exact hmono P Q hP hQ h)
    (by
      intro z
      refine ⟨_, tri 0 z 0, ?_, ?_⟩
      · intro u
        change 0 ≤ support ({0, (z : E), 0} : Finset E) (Finset.insert_nonempty _ _) (u : E)
        simp [support]
      · change 0 < support ({0, (z : E), 0} : Finset E) (Finset.insert_nonempty _ _) (z : E)
        simp [support, norm_eq_of_mem_sphere])
  exact ⟨μ, inferInstance, fun a b c ↦ values _ (tri a b c), value⟩

/--
For a homogeneous price, wire normalization and the half-perimeter upper
bound suffice for the flat diagonal law. The three edge segments of a triangle
sum to its difference body, forcing the upper bound to be attained.
-/
theorem homogeneousFlatLaw_of_triangle_le
    (δ : Finset E → ℝ)
    (hjoint : JointlyConvexPrice δ) (hmono : ∀ ⦃S T : Finset E⦄, S.Nonempty → S ⊆ T → δ S ≤ δ T)
    (hsubmod : IntersectingSubmodular δ)
    (hscale : ∀ (S : Finset E), S.Nonempty → ∀ r : ℝ, 0 < r → δ (S.image (r • ·)) = r * δ S)
    (hpair : ∀ a b : E, δ {a, b} = dist a b)
    (hupper : ∀ a b c : E, δ {a, b, c} ≤ (dist a b + dist b c + dist c a) / 2)
    (S : Finset E) (hS : S.Nonempty)
    : δ S = width S := by
  have hsingle (x : E) : δ {x} = 0 := by simpa using hpair x x
  have hsum := price_add_le_of_jointConvex δ hjoint hscale
  have htrans := price_translate_of_add_le δ hsum hsingle
  have hseg := price_add_segment δ hmono htrans hsubmod hsum hpair
  borelize E
  obtain ⟨μ, _, hμ, hμS⟩ := exists_measure_of_price δ (hsingle 0)
    (fun S hS a b c ↦ by rw [price_add_triangle δ hsum hseg hupper S hS, width_triangle])
    (price_le_of_support_le hjoint hmono) S hS
  obtain ⟨ν, _, hν, hνS⟩ := exists_measure_of_price width (width_singleton 0)
    (fun S hS a b c ↦ width_add hS (Finset.insert_nonempty _ _))
    (fun P Q hP hQ h ↦ width_le_support hP hQ (support_le_of_sphereSupport_le h)) S hS
  have heq : μ = ν :=
    Schanuel.ExteriorCost.SphereMoments.eq_of_triangle_integrals μ ν fun v w ↦ by
      simpa [sphereSupport, support, max_assoc] using (hμ 0 v w).trans (hν 0 v w).symm
  rw [← hμS, heq, hνS]

end

end DiagonalPrice

end OAI.NumberTheory.Transcendence.TensorRate
