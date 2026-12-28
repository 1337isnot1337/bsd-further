/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Slot
import Mathlib.LinearAlgebra.StdBasis

/-!
# Slicing row bases
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set
open scoped Matrix

section

variable {K m n p : Type*} [Field K]

/-- Span of selected rows. -/
def rs (A : Matrix m n K) (S : Set m) : Submodule K (n → K) := Submodule.span K (A.row '' S)

lemma rs_mono (A : Matrix m n K) : Monotone (rs A) :=
  fun _ _ h => Submodule.span_mono (image_mono h)

lemma rs_le {A : Matrix m n K} {S : Set m} {N : Submodule K (n → K)} :
    rs A S ≤ N ↔ ∀ i ∈ S, A i ∈ N := by
  simp [rs, Submodule.span_le, subset_def]
  rfl

lemma mem_rs {S : Set m} (A : Matrix m n K) {i} (h : i ∈ S) : A i ∈ rs A S :=
  rs_le.mp le_rfl _ h

lemma rs_union (A : Matrix m n K) (S R) : rs A (S ∪ R) = rs A S ⊔ rs A R := by
  rw [rs, image_union, Submodule.span_union]; rfl

lemma rs_empty (A : Matrix m n K) : rs A ∅ = ⊥ := by simp [rs]

lemma rs_univ (A : Matrix m n K) :
    rs A univ = Submodule.span K (range A.row) := by simp [rs]

lemma rs_map [Fintype n] (A : Matrix m n K) (B : Matrix n p K) (S) :
    (rs A S).map B.vecMulLinear = rs (A * B) S := by
  rw [rs, Submodule.map_span, image_image]
  rfl

open scoped Classical in
/-- Matrix with unselected rows erased. -/
def mask (A : Matrix m n K) (S : Set m) : Matrix m n K :=
  Matrix.of fun i => if i ∈ S then A i else 0

open scoped Classical in
lemma mask_apply (A : Matrix m n K) (S i) :
    mask A S i = if i ∈ S then A i else 0 := rfl

lemma rs_mask (A : Matrix m n K) (S R) :
    rs (mask A S) R = rs A (S ∩ R) := by
  refine le_antisymm (rs_le.mpr fun i hi => ?_) (rs_le.mpr fun i hi => ?_)
  · rw [mask_apply]; split
    · exact mem_rs _ ⟨by assumption, hi⟩
    · exact zero_mem _
  · simpa [mask_apply, hi.1] using mem_rs (mask A S) hi.2

lemma span_mask (A : Matrix m n K) (S) :
    Submodule.span K (range (mask A S).row) = rs A S := by
  rw [← rs_univ, rs_mask, inter_univ]

lemma mask_mul [Fintype n] (A : Matrix m n K) (S) (B : Matrix n p K) :
    mask A S * B = mask (A * B) S := by
  ext i j
  rw [mask_apply]
  simp only [Matrix.mul_apply, mask_apply]
  split
  · rfl
  · simp

lemma mask_pos (A : Matrix m n K) {S i} (hi : i ∈ S) : mask A S i = A i :=
  (mask_apply ..).trans (ite_eq_left hi)

lemma mask_neg (A : Matrix m n K) {S i} (hi : i ∉ S) : mask A S i = 0 :=
  (mask_apply ..).trans (ite_eq_right hi)

lemma mask_empty (A : Matrix m n K) : mask A ∅ = 0 := by ext; simp [mask_apply]

lemma mask_compl (A : Matrix m n K) (S) : mask A S + mask A Sᶜ = A := by
  ext i j
  by_cases h : i ∈ S <;> simp [mask_apply, h]

variable [Fintype n] [DecidableEq n]

variable {B : Matrix n n K}

lemma mem_rs_iff (h : IsUnit B) {x : n → K} {U} :
    x ∈ rs B U ↔ ∀ i ∉ U, (x ᵥ* B⁻¹) i = 0 := by
  -- Right multiplication by B⁻¹ takes the selected rows to coordinate vectors.
  have inj : Function.Injective B⁻¹.vecMulLinear :=
    Matrix.vecMul_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr h)
  have rows : (1 : Matrix n n K).row = ⇑(Pi.basisFun K n) := by
    funext i j
    simp [Matrix.row, Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  rw [← Submodule.comap_map_eq_of_injective inj (rs B U), Submodule.mem_comap,
    rs_map, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h), rs, rows]
  exact Pi.mem_spanSubset_iff

lemma rs_top (h : IsUnit B) : rs B univ = ⊤ := by ext; simp [mem_rs_iff h]

lemma rs_inter (h : IsUnit B) (S R) : rs B (S ∩ R) = rs B S ⊓ rs B R := by
  ext x
  simp only [Submodule.mem_inf, mem_rs_iff h, ← Function.support_subset_iff',
    Set.subset_inter_iff]

lemma finrank_rs (h : IsUnit B) (S) : Module.finrank K (rs B S) = Nat.card S := by
  classical
  have hr := (Matrix.linearIndependent_rows_of_isUnit h).comp (Subtype.val : S → n) Subtype.val_injective
  have he := finrank_span_eq_card hr
  rw [Set.range_comp, Subtype.range_coe_subtype] at he
  exact he.trans (Nat.card_eq_fintype_card.symm)

lemma rs_le_rs (h : IsUnit B) {A : Matrix m n K} {U V} :
    rs A U ≤ rs B V ↔ ∀ i ∈ U, ∀ j ∉ V, (A * B⁻¹) i j = 0 := by
  simp only [rs_le, mem_rs_iff h]; rfl

end

namespace Slot

variable {K : Type*} [Field K]
variable {ι : Type} [Fintype ι]
variable {s : Slot ι} {A B : s.Ops K} {U V : Set (ι → ℝ)}

lemma row_mono (h : ∀ x : s.idx, s.ages x ∈ U → s.ages x ∈ V) :
    s.row A U ≤ s.row A V :=
  rs_mono _ (show s.ages ⁻¹' U ⊆ s.ages ⁻¹' V from h)

lemma row_empty (A : s.Ops K) : s.row A ∅ = ⊥ := rs_empty _

lemma row_union (A : s.Ops K) (U V) :
    s.row A (U ∪ V) = s.row A U ⊔ s.row A V :=
  rs_union _ (s.ages ⁻¹' U) _

lemma prod_entry_ne {x y : s.idx} (h : s.prod A x y ≠ 0) :
    x.1 = y.1 ∧ ∀ i, A i (x.2 i) (y.2 i) ≠ 0 := by
  simpa [Slot.prod_apply, Finset.prod_eq_zero_iff] using h

/-- A nonzero masked entry preserves coordinates off the active axes.
Only the active factors contribute to its value. -/
lemma mask_prod_of_ne {I : Finset ι} (inactive : ∀ i ∉ I, A i = 1)
    {S : Set s.idx} {x y : s.idx} (h : mask (s.prod A) S x y ≠ 0) :
    x ∈ S ∧ (∀ i ∉ I, x.2 i = y.2 i) ∧
      mask (s.prod A) S x y = ∏ i ∈ I, A i (x.2 i) (y.2 i) := by
  have hx : x ∈ S := by
    by_contra he
    rw [mask_neg _ he] at h
    exact h rfl
  rw [mask_pos _ hx] at h ⊢
  obtain ⟨aux, factors⟩ := prod_entry_ne h
  have same (i) (hi : i ∉ I) : x.2 i = y.2 i := by
    by_contra hne
    apply factors i
    rw [inactive i hi, Matrix.one_apply_ne hne]
  refine ⟨hx, same, ?_⟩
  rw [prod_apply, ite_eq_left aux]
  symm
  apply Finset.prod_subset (Finset.subset_univ I)
  intro i _ hi
  rw [inactive i hi, same i hi, Matrix.one_apply_eq]

variable [DecidableEq ι]

lemma row_univ (hA : ∀ i, IsUnit (A i)) : s.row A univ = ⊤ :=
  rs_top (s.prod_isUnit hA)

lemma row_inter (hA : ∀ i, IsUnit (A i)) (U V) :
    s.row A (U ∩ V) = s.row A U ⊓ s.row A V :=
  rs_inter (s.prod_isUnit hA) (s.ages ⁻¹' U) _

lemma row_le (hB : ∀ i, IsUnit (B i))
    (h : ∀ x y : s.idx, s.ages x ∈ U →
      (∀ i, (A i * (B i)⁻¹) (x.2 i) (y.2 i) ≠ 0) →
      s.ages y ∈ V) :
    s.row A U ≤ s.row B V := by
  apply (rs_le_rs (A := s.prod A) (s.prod_isUnit hB)).mpr
  intro x hx y hy
  rw [s.inv_prod hB, ← s.prod_mul]
  by_contra hp
  exact hy (h _ _ hx (prod_entry_ne hp).2)

/-- The same row span using another basis on axes irrelevant to the event. -/
lemma row_congr_inactive {I} (hA : ∀ i, IsUnit (A i)) (hB : ∀ i, IsUnit (B i))
    (h : ∀ i ∈ I, A i = B i)
    (hu : ∀ x y : s.idx, s.ages x ∈ U → EqOn (s.ages x) (s.ages y) I → s.ages y ∈ U) :
    s.row A U = s.row B U := by
  have aux {A B : s.Ops K} (hb : ∀ i, IsUnit (B i)) (he : ∀ i ∈ I, A i = B i) :
      s.row A U ≤ s.row B U := by
    apply row_le hb
    intro x y hx hh
    refine hu x y hx fun i hi => congrArg (s.pos i) ?_
    by_contra hne
    apply hh i
    rw [he i hi, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hb i)),
      Matrix.one_apply_ne hne]
  exact le_antisymm (aux hB h) (aux hA fun i hi => (h i hi).symm)

lemma row_le_of_triangular (hB : ∀ i, IsUnit (B i)) (hs : ∀ i, 0 < s.span i)
    (hu : ∀ y z, y ∈ U → z ≤ y → z ∈ U)
    (ht : ∀ i j k, j < k → (A i * (B i)⁻¹) j k = 0) :
    s.row A U ≤ s.row B U := by
  apply row_le hB
  intro x y hx hh
  refine hu _ _ hx fun i => (s.pos_strictMono i (hs i)).monotone ?_
  exact not_lt.mp fun h => hh i (ht i _ _ h)

end Slot

end OAI.NumberTheory.BSD.RADCOM.Jet
