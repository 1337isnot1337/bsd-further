/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Logic.Equiv.Fintype
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Route

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
namespace Route

variable {l m n : ℕ}
variable (r : Route l m n)

/-- Inner indices i of route (a prefix). -/
abbrev Node := {i : Fin l // ∃ k, r.y i k}

/-- Sum over all inner indices when the summand vanishes outside the route. -/
theorem sum_nodes {M : Type*} [AddCommMonoid M] (g : r.Node → M) (f : Fin l → M)
    (outside : ∀ i, (¬ ∃ j, r.y i j) → f i = 0)
    (onNode : ∀ a : r.Node, g a = f a) :
    ∑ a, g a = ∑ i, f i :=
  Fintype.sum_of_injective Subtype.val Subtype.val_injective g f
    (fun i hi => outside i fun h => hi ⟨⟨i, h⟩, rfl⟩) onNode

def row (i : r.Node) : Fin m := i.property.choose

theorem row_mem (i : r.Node) : r.y i (r.row i) := i.property.choose_spec

theorem row_eq (i : r.Node) (k : Fin m) : r.y i k ↔ r.row i = k := by
  constructor
  · intro h
    rcases le_total k (r.row i) with le | le
    · exact (r.ychain (r.row_mem i) h le_rfl le).2
    · exact (r.ychain h (r.row_mem i) le_rfl le).2.symm
  · rintro rfl
    apply row_mem

def Mark (i : r.Node) := ∃ j, r.x i j

variable {r}

def lane {i : r.Node} (h : r.Mark i) : Fin n := h.choose

theorem lane_mem {i : r.Node} (h : r.Mark i) : r.x i (lane h) := h.choose_spec

theorem lane_eq {i : r.Node} (h : r.Mark i) (j : Fin n) : r.x i j ↔ lane h = j := by
  constructor
  · intro hj
    rcases le_total (lane h) j with le | le
    · exact (r.xchain (lane_mem h) hj le_rfl le).2
    · exact (r.xchain hj (lane_mem h) le_rfl le).2.symm
  · rintro rfl
    apply lane_mem

open Finset Equiv.Perm in
/--
An injection on a prefix minimizes the weighted column sum at the identity
if the weights on the moved nodes are positive and strictly decreasing.
Extend the injection to a permutation and give the extra columns weight zero.
-/
private theorem priority_aux
    (cost : r.Node → Fin l → ℤ) (f : r.Node → Fin l) (inj : Function.Injective f)
    (wt : r.Node → ℤ) (lin : ∀ i j, cost i j = wt i * j.val)
    (pos : ∀ i, f i ≠ i → 0 < wt i)
    (strict : ∀ i j, f i ≠ i → f j ≠ j → i.val < j.val → wt j < wt i)
    (ne : f ≠ Subtype.val) :
    ∑ i, cost i i < ∑ i, cost i (f i) := by
  obtain ⟨σ, ext⟩ := Equiv.Perm.exists_extending_pair Subtype.val f Subtype.val_injective inj
  have moved (i : r.Node) (hi : i.val ∈ σ.support) : f i ≠ i := by
    rw [← ext i]
    exact mem_support.mp hi
  let w (i : Fin l) := if h : ∃ k, r.y i k then wt ⟨i, h⟩ else 0
  let col (i : Fin l) : ℤ := i.val
  have decrease {i j : Fin l} (hi : i ∈ σ.support) (hj : j ∈ σ.support) (lt : i < j)
      (node : ∃ k, r.y i k) : w j < w i := by
    rw [show w i = wt ⟨i, node⟩ from dite_eq_left node]
    unfold w
    split
    · rename_i other
      exact strict ⟨i, node⟩ ⟨j, other⟩ (moved _ hi) (moved _ hj) lt
    · exact pos ⟨i, node⟩ (moved _ hi)
  have anti : AntivaryOn w col σ.support := by
    intro i hi j hj lt
    have ij : i < j := Int.ofNat_lt.mp lt
    by_cases h : ∃ k, r.y i k
    · exact (decrease hi hj ij h).le
    have miss : ¬ ∃ k, r.y j k := fun ⟨k, hk⟩ => h (r.closed hk ij.le)
    simp [w, h, miss]
  -- The least moved column and its preimage reverse order under σ.
  obtain ⟨a, ha⟩ := Function.ne_iff.mp ne
  have ma : a.val ∈ σ.support := by
    rw [mem_support, ext]
    exact ha
  let i := σ.support.min' ⟨a, ma⟩
  have hi : i ∈ σ.support := min'_mem _ _
  have node := r.closed (r.row_mem a) (show i ≤ a.val from min'_le _ _ ma)
  have hj : σ.symm i ∈ σ.support := apply_mem_support.mp (by simpa using hi)
  have left : i < σ.symm i :=
    lt_of_le_of_ne (min'_le _ _ hj) fun e => mem_support.mp hi (by simpa using congrArg σ e)
  have right : i < σ i :=
    lt_of_le_of_ne (min'_le _ _ (apply_mem_support.mpr hi)) (mem_support.mp hi).symm
  have inversion : ¬ AntivaryOn w (col ∘ σ) σ.support := by
    intro h
    apply (decrease hi hj left node).not_ge
    apply h hj hi
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact Int.ofNat_lt.mpr right
  have cmp := (anti.sum_mul_lt_sum_mul_comp_perm_iff (σ := σ)
    (coe_support_eq_set_support σ).symm.subset).mpr inversion
  -- Outside the support the difference is zero. Outside the route the weight is zero.
  rw [← sub_pos, ← sum_sub_distrib] at cmp ⊢
  refine cmp.trans_eq ((sum_subset (subset_univ σ.support) ?_).trans ?_)
  · intro j _ hj
    rw [notMem_support.mp hj, sub_self]
  symm
  refine r.sum_nodes _ _ (fun j hj => by simp [w, hj]) ?_
  intro j
  simp [lin, w, col, j.property, ext]

/-- The X lanes decrease along marked nodes and the Y rows increase.
Both choices give strictly decreasing positive multipliers there. -/
def cx (i : Fin l) (j : Fin n) : ℤ := (j.val + 1 : ℤ) * i.val
def cy (k : Fin m) (i : Fin l) : ℤ := (m - (k.val : ℤ)) * i.val

variable (r)

def cx' (i : r.Node) (a : Fin l) := if h : r.Mark i then cx a (lane h) else 0

/--
Weight in determinant term with column assignment f,
row permutation p.
-/
def charge (f : r.Node → Fin l) (p : Equiv.Perm r.Node) :=
  ∑ i, (r.cx' i (f i) + cy (r.row (p i)) (f i))

/--
Both X and Y contributions minimized in diagonal term;
unique minimum for their sum.
-/
theorem priority
    (f : r.Node → Fin l) (p : Equiv.Perm r.Node) (inj : Function.Injective f)
    (rule : ∀ i, ¬ r.Mark i → f i = i) (low : r.charge f p ≤ r.charge Subtype.val 1)
    : f = Subtype.val ∧ p = 1 := by
  have x (ne : f ≠ Subtype.val) : ∑ i, r.cx' i i < ∑ i, r.cx' i (f i) := by
    have mark i (ne : f i ≠ i) : r.Mark i := of_not_not fun h => ne (rule i h)
    refine priority_aux _ f inj
      (fun i => if h : r.Mark i then ((lane h).val + 1 : ℤ) else 0)
      (fun i j => by simp [cx', cx, dite_mul])
      (fun i hi => by
        rw [dite_eq_left (mark i hi)]
        positivity)
      ?_ ne
    intro i j hi hj lt
    rw [dite_eq_left (mark i hi), dite_eq_left (mark j hj)]
    have dec : lane (mark j hj) < lane (mark i hi) := lt_of_not_ge fun le =>
      lt.ne (r.xchain (lane_mem (mark i hi)) (lane_mem (mark j hj)) lt.le le).1
    omega
  have y (ne : f ∘ p.symm ≠ Subtype.val)
      : ∑ i, cy (r.row i) i.val < ∑ i, cy (r.row i) ((f ∘ p.symm) i) := by
    refine priority_aux
      (fun i => cy (r.row i))
      _ (inj.comp p.symm.injective)
      (fun i => m - ((r.row i).val : ℤ))
      (fun _ _ => rfl)
      (fun i _ => by omega)
      ?_ ne
    intro i j _ _ lt
    have : r.row i < r.row j :=
      lt_of_not_ge fun le => lt.ne (r.ychain (r.row_mem i) (r.row_mem j) lt.le le).1
    omega
  have reindex : (∑ i, cy (r.row (p i)) (f i)) = ∑ i, cy (r.row i) ((f ∘ p.symm) i) := by
    conv => rhs; rw [← Equiv.sum_comp p]
    simp
  simp only [charge, Finset.sum_add_distrib, Equiv.Perm.one_apply, reindex] at low
  by_cases hp : f ∘ p.symm = Subtype.val
  · rw [hp, add_le_add_iff_right] at low
    have hf : f = Subtype.val := by_contra fun ne => (x ne).not_ge low
    rw [hf] at hp
    refine ⟨hf, Equiv.ext fun i => Subtype.ext ?_⟩
    simpa using (congrFun hp (p i)).symm
  · have ylt := y hp
    by_cases hf : f = Subtype.val
    · subst f; omega
    · have := x hf; omega

end Route
end Burke
end OAI.NumberTheory.EllipticRank.Apex
