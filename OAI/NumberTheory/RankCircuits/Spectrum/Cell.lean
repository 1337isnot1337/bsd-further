/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.Convex.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A strict halfspace; for zero normal, all or nothing. -/
def half (x : E) (b : ℝ) : Set E := {k | ⟪x, k⟫ < b}

/-- An open polyhedron, containing or at positive distance from zero. -/
inductive IsCell : Set E → Prop
  | univ : IsCell univ
  | empty : IsCell ∅
  | cut {U : Set E} (h : IsCell U) (x : E) (b : ℝ) (hx : x ≠ 0) (hok : 0 ∈ U → b ≠ 0)
    : IsCell (U ∩ half x b)

@[simp] lemma mem_half {x k : E} {b : ℝ} : k ∈ half x b ↔ ⟪x, k⟫ < b := Iff.rfl

variable {U V : Set E}

lemma IsCell.inter_half (h : IsCell U) (x : E) (b : ℝ) (hok : 0 ∈ U → b ≠ 0) :
    IsCell (U ∩ half x b) := by
  by_cases hx : x = 0
  · by_cases hb : 0 < b <;> simp [half, hx, hb, h, IsCell.empty]
  · exact h.cut _ _ hx hok

lemma isCell_half (x : E) {b : ℝ} (hb : b ≠ 0) : IsCell (half x b) := by
  simpa using IsCell.univ.inter_half x b (fun _ => hb)

lemma IsCell.inter (h : IsCell U) (g : IsCell V) : IsCell (U ∩ V) := by
  induction g with
  | univ => simpa using h
  | empty => simp [IsCell.empty]
  | cut _ x b hx hok ih =>
    rw [← inter_assoc]
    exact ih.cut _ _ hx (fun h0 => hok h0.2)

lemma IsCell.isOpen (h : IsCell U) : IsOpen U := by
  induction h with
  | univ => exact isOpen_univ
  | empty => exact isOpen_empty
  | cut _ _ _ _ _ ih => exact ih.inter (isOpen_lt (by fun_prop) continuous_const)

lemma IsCell.closedAt_zero (h : IsCell U) : 0 ∈ closure U → 0 ∈ U := by
  induction h with
  | univ => simp
  | empty => simp
  | cut _ x b _ hok ih =>
    intro h0
    obtain ⟨hU, hhalf⟩ := closure_inter_subset h0
    have hcont : Continuous (inner ℝ x) := by fun_prop
    have hle : ⟪x, (0 : E)⟫ ≤ b := closure_lt_subset_le hcont continuous_const hhalf
    have hmem := ih hU
    exact ⟨hmem, hle.lt_of_ne (by simpa using (hok hmem).symm)⟩

lemma IsCell.convex (h : IsCell U) : Convex ℝ U := by
  induction h with
  | univ => exact convex_univ
  | empty => exact convex_empty
  | cut _ x _ _ _ ih =>
    exact ih.inter (convex_halfSpace_lt (innerₗ E x).isLinear _)

lemma half_smul (x : E) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    t • half x b = half x (t * b) := by
  ext k
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_half, mem_half,
    inner_smul_right, inv_mul_lt_iff₀ ht]

lemma smul_allowed {b t : ℝ} (ht : 0 < t) (hok : 0 ∈ U → b ≠ 0) :
    0 ∈ t • U → t * b ≠ 0 := by
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne', smul_zero]
  exact fun h0 => mul_ne_zero ht.ne' (hok h0)

lemma IsCell.smul (h : IsCell U) {t : ℝ} (ht : 0 < t) : IsCell (t • U) := by
  induction h with
  | univ => rw [smul_set_univ₀ ht.ne']; exact .univ
  | empty => rw [smul_set_empty]; exact .empty
  | cut _ x b hx hok ih =>
    rw [smul_set_inter₀ ht.ne', half_smul _ _ ht]
    exact ih.cut _ _ hx (smul_allowed ht hok)

end OAI.NumberTheory.RankCircuits.Spectrum
