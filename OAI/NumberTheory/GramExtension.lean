/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-!
# Extending mixed Gram data

The span of the selected pairs is the graph of an isometry. For any remaining
pair, the mixed entries determine the projection onto the image. The norm
bound forces the orthogonal component to vanish.
-/

namespace OAI.NumberTheory

open scoped RealInnerProductSpace

variable {ι J E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Extend agreement of two inner products from paired generators to their span. -/
private theorem inner_on_pairs (u : J → E) (v : J → F) (a : E) (b : F)
    (h : ∀ j, ⟪b, v j⟫ = ⟪a, u j⟫) {z : E × F}
    (hz : z ∈ Submodule.span ℝ (Set.range fun j => (u j, v j))) :
    ⟪b, z.2⟫ = ⟪a, z.1⟫ := by
  induction hz using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨j, rfl⟩ := hz
    exact h j
  | zero => simp
  | add _ _ _ _ hp hq => simp only [Prod.snd_add, Prod.fst_add, inner_add_right, hp, hq]
  | smul _ _ _ hp => simp only [Prod.smul_snd, Prod.smul_fst, real_inner_smul_right, hp]

/-- A spanning subfamily determines a unique real linear isometry on the whole
family exactly when its mixed Gram entries agree and target norms do not grow. -/
public theorem gram_extension (x : ι → E) (y : ι → F) (e : J → ι)
    (hs : Submodule.span ℝ (Set.range (x ∘ e)) = ⊤) :
    (∃! U : E →ₗᵢ[ℝ] F, ∀ i, U (x i) = y i) ↔
      (∀ i j, ⟪y i, y (e j)⟫ = ⟪x i, x (e j)⟫) ∧ (∀ i, ‖y i‖ ≤ ‖x i‖) := by
  constructor
  · rintro ⟨U, hU, _⟩
    constructor
    · intro i j
      rw [← hU, ← hU, U.inner_map_map]
    · intro i
      rw [← hU, U.norm_map]
  rintro ⟨mixed, bound⟩
  let G := Submodule.span ℝ (Set.range fun j => (x (e j), y (e j)))
  let p := (LinearMap.fst ℝ E F).domRestrict G
  let q := (LinearMap.snd ℝ E F).domRestrict G
  have test (i : ι) (z : G) : ⟪y i, q z⟫ = ⟪x i, p z⟫ :=
    inner_on_pairs (x ∘ e) (y ∘ e) _ _ (mixed i) z.property
  have gram (z w : G) : ⟪q z, q w⟫ = ⟪p z, p w⟫ := by
    refine inner_on_pairs (x ∘ e) (y ∘ e) (p z) (q z) ?_ w.property
    intro j
    rw [real_inner_comm, real_inner_comm _ (p z)]
    exact test (e j) z

  -- A vertical vector in the graph has second coordinate of norm zero.
  have inj : Function.Injective p := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have hq : q z = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [gram, hz, inner_zero_left]
    exact Subtype.ext (Prod.ext hz hq)
  have surj : Function.Surjective p := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨(x (e j), y (e j)), Submodule.subset_span ⟨j, rfl⟩⟩, rfl⟩

  let lift := (LinearEquiv.ofBijective p ⟨inj, surj⟩).symm
  have first (a : E) : p (lift a) = a := lift.symm_apply_apply a
  let U : E →ₗᵢ[ℝ] F := (q.comp lift.toLinearMap).isometryOfInner (by
    intro a b
    change ⟪q (lift a), q (lift b)⟫ = ⟪a, b⟫
    rw [gram, first, first])
  -- The squared residual is the difference of the two squared norms.
  have maps (i : ι) : U (x i) = y i := by
    have cross : ⟪y i, U (x i)⟫ = ‖x i‖ ^ 2 := by
      exact (test i (lift (x i))).trans (by rw [first, real_inner_self_eq_norm_sq])
    have small := pow_le_pow_left₀ (norm_nonneg _) (bound i) 2
    apply Eq.symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq_real, cross, U.norm_map]
    linarith only [small]
  refine ⟨U, maps, ?_⟩
  intro V hV
  have eq : V.toLinearMap = U.toLinearMap :=
    LinearMap.ext_on_range hs fun j => (hV (e j)).trans (maps (e j)).symm
  exact LinearIsometry.ext (LinearMap.congr_fun eq)

/-- If only the family span is generated, restrict the domain to that span
to recover all Gram entries without extending to the ambient space. -/
public theorem gram_eq_of_span_eq (x : ι → E) (y : ι → F) (e : J → ι)
    (hs : Submodule.span ℝ (Set.range (x ∘ e)) = Submodule.span ℝ (Set.range x))
    (mixed : ∀ i j, ⟪y i, y (e j)⟫ = ⟪x i, x (e j)⟫)
    (bound : ∀ i, ‖y i‖ ≤ ‖x i‖) (i j : ι) :
    ⟪y i, y j⟫ = ⟪x i, x j⟫ := by
  let V := Submodule.span ℝ (Set.range x)
  let v : ι → V := fun k => ⟨x k, Submodule.subset_span (Set.mem_range_self k)⟩
  have full : Submodule.span ℝ (Set.range (v ∘ e)) = ⊤ :=
    (V.span_range_subtype_eq_top_iff (s := x ∘ e) (fun k => (v (e k)).property)).mpr hs
  obtain ⟨U, hU, _⟩ := (gram_extension v y e full).mpr ⟨mixed, bound⟩
  rw [← hU, ← hU]
  exact U.inner_map_map (v i) (v j)

end OAI.NumberTheory
