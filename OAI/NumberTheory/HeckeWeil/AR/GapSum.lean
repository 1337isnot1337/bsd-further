/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Order.SupIndep
public import Mathlib.Data.Fintype.BigOperators
public import OAI.NumberTheory.HeckeWeil.AR.Rank

/-!
# Gaps of sums. Rank additivity defects.

* Gap from `x` to `y` subadditive on joins (in `x`) or meets (in `y`).
* `redundancy` = defect in rank additivity on a finite family. Monotone in the
  indexing finset. It vanishes precisely on independent families.
* `Nominal s x w e` for almost direct family `x` of approximate ranks `w`,
  both claims within summed error budget `e`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

variable {L α : Type*}

namespace Val
variable [Lattice L] (v : Val L)

lemma gap_add_source (x y z : L) : v.gap (x ⊔ y) z ≤ v.gap x z + v.gap y z := by
  simpa only [sup_idem] using v.gap_sup_le x y z z

lemma gap_add_target (x y z : L) : v.gap x (y ⊓ z) ≤ v.gap x y + v.gap x z := by
  simpa only [inf_idem] using v.gap_inf_le x x y z

lemma gap_sup_sum [OrderBot L] (s : Finset α) (x : α → L) (z : L) :
    v.gap (s.sup x) z ≤ ∑ i ∈ s, v.gap (x i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.gap_of_le bot_le]
  | insert i s h ih =>
    rw [Finset.sup_insert, Finset.sum_insert h]
    exact (v.gap_add_source ..).trans (add_le_add le_rfl ih)

end Val

section
variable [ValLat L]

lemma gap_add_source (x y z : L) : gap (x ⊔ y) z ≤ gap x z + gap y z :=
  (lenVal L).gap_add_source ..

lemma gap_add_target (x y z : L) : gap x (y ⊓ z) ≤ gap x y + gap x z :=
  (lenVal L).gap_add_target ..

lemma gap_sup_sum [OrderBot L] (s : Finset α) (x : α → L) (z : L) :
    gap (s.sup x) z ≤ ∑ i ∈ s, gap (x i) z :=
  (lenVal L).gap_sup_sum ..

end

variable [RankLat L]

lemma gap_le_len (x y : L) : gap x y ≤ len x :=
  sub_le_self _ (len_nonneg _)

lemma len_add_sup (x y : L) : len (x ⊔ y) ≤ len x + len y := by
  rw [← len_val]
  exact le_add_of_nonneg_left (len_nonneg _)

lemma len_sum (s : Finset α) (x : α → L) :
    len (s.sup x) ≤ ∑ i ∈ s, len (x i) := by
  simpa [gap_eq] using gap_sup_sum s x ⊥

/-- Directness defect. -/
def redundancy (s : Finset α) (x : α → L) := (∑ i ∈ s, len (x i)) - len (s.sup x)

lemma redundancy_nonneg (s : Finset α) (x : α → L) : 0 ≤ redundancy s x :=
  sub_nonneg.mpr (len_sum ..)

variable {s : Finset α}

lemma redundancy_insert [DecidableEq α] {i} (h : i ∉ s) (x : α → L) :
    redundancy (insert i s) x = redundancy s x + len (x i ⊓ s.sup x) := by
  unfold redundancy
  rw [Finset.sum_insert h, Finset.sup_insert]
  linarith [len_val (x i) (s.sup x)]

/-- Nominal masses of almost-direct cells. -/
def Nominal (s : Finset α) (x : α → L) (w : α → ℝ) (e : ℝ) : Prop :=
  (∑ i ∈ s, |len (x i) - w i|) + redundancy s x ≤ e

variable {ι : Type*} {x : ι → L}

lemma supIndep_iff_redundancy {s : Finset ι} : s.SupIndep x ↔ redundancy s x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [redundancy]
  | @insert i s hi ih =>
    rw [redundancy_insert hi,
      add_eq_zero_iff_of_nonneg (redundancy_nonneg ..) (len_nonneg _), ← ih, len_eq_zero,
      ← disjoint_iff]
    exact ⟨fun h => ⟨h.subset (Finset.subset_insert ..),
      h (Finset.subset_insert ..) (Finset.mem_insert_self ..) hi⟩,
      fun ⟨hs, hd⟩ => hs.insert hd⟩

lemma iSupIndep_iff_len [Fintype ι] :
    iSupIndep x ↔ len (⨆ i, x i) = ∑ i, len (x i) := by
  rw [iSupIndep_iff_supIndep_univ, supIndep_iff_redundancy, redundancy, sub_eq_zero,
    Finset.sup_eq_iSup, eq_comm]
  simp

end OAI.NumberTheory.HeckeWeil.AR

open OAI.NumberTheory.HeckeWeil.AR

namespace iSupIndep
variable {L : Type*} [RankLat L] {ι : Type*} {x y z : ι → L}

lemma len_iSup [Fintype ι] (h : iSupIndep x) : len (⨆ i, x i) = ∑ i, len (x i) :=
  iSupIndep_iff_len.mp h

lemma len_iSup_of_le [Fintype ι] (h : iSupIndep z) (hx : ∀ i, x i ≤ z i) :
    len (⨆ i, x i) = ∑ i, len (x i) :=
  (h.mono hx).len_iSup

/-- Gap between assemblies in independent blocks. -/
lemma gap_iSup [Fintype ι] (h : iSupIndep z) (hx : ∀ i, x i ≤ z i) (hy : ∀ i, y i ≤ z i) :
    gap (⨆ i, x i) (⨆ i, y i) = ∑ i, gap (x i) (y i) := by
  simp only [gap_eq_sup]
  rw [← iSup_sup_eq, h.len_iSup_of_le (fun i => sup_le (hx i) (hy i)), h.len_iSup_of_le hy,
    Finset.sum_sub_distrib]

lemma inf_iSup_iSup [Finite ι] (h : iSupIndep z) (hx : ∀ i, x i ≤ z i) (hy : ∀ i, y i ≤ z i) :
    (⨆ i, x i) ⊓ (⨆ i, y i) = ⨆ i, x i ⊓ y i := by
  cases nonempty_fintype ι
  symm
  apply eq_of_len_eq (iSup_le fun i => inf_le_inf (le_iSup x i) (le_iSup y i))
  rw [h.len_iSup_of_le (fun i => inf_le_of_left_le (hx i))]
  have he := h.gap_iSup hx hy
  simp only [gap_eq] at he
  rwa [h.len_iSup_of_le hx, Finset.sum_sub_distrib, sub_right_inj, eq_comm] at he

lemma inf_iSup_component (h : iSupIndep z) (hx : ∀ i, x i ≤ z i) (i : ι) :
    z i ⊓ (⨆ j, x j) = x i := by
  have hd : Disjoint (⨆ j, ⨆ (_ : j ≠ i), x j) (z i) :=
    (h i).symm.mono_left (iSup₂_mono fun j _ => hx j)
  rw [iSup_split_single x i, inf_comm, sup_inf_assoc_of_le _ (hx i), hd.eq_bot, sup_bot_eq]

end iSupIndep
