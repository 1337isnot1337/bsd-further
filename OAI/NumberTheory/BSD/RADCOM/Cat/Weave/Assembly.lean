/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Lemmas

/-!
# Assembly over finite subsets

Universal property of Finset with disjoint union: a disjointly-graded
commutative monoid accepts an assembly extending prescribed singletons.
Used to construct compatible families of arrows and cuts on Weaves.
-/

open Finset
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WeaveAux

/-- Multiplication over disjoint unions, in raw style. -/
public structure Assembly (ι α : Type*) [DecidableEq ι] where
  good : Finset ι → α → Prop
  unit : α
  mul : Finset ι → Finset ι → α → α → α
  unit_good : good ∅ unit
  mul_good {s t x y} : Disjoint s t → good s x → good t y → good (s ∪ t) (mul s t x y)
  unit_mul {s x} : good s x → mul ∅ s unit x = x
  comm {s t x y} : Disjoint s t → good s x → good t y → mul s t x y = mul t s y x
  assoc {s t u x y z}
    : Disjoint s t → Disjoint s u → Disjoint t u → good s x → good t y → good u z
      → mul (s ∪ t) u (mul s t x y) z = mul s (t ∪ u) x (mul t u y z)

namespace Assembly
variable {ι α : Type*} [DecidableEq ι] (A : Assembly ι α)

/-- A product formed by adjoining one fresh label at a time. -/
private inductive Built (f : ι → α) : Finset ι → α → Prop
  | empty : Built f ∅ A.unit
  | step {i s x} : i ∉ s → Built f s x → Built f (insert i s) (A.mul {i} s (f i) x)

variable {A} {f : ι → α} (hf : ∀ i, A.good {i} (f i)) {s : Finset ι} {x : α}

include hf in
private lemma Built.good (h : A.Built f s x) : A.good s x := by
  induction h with
  | empty => exact A.unit_good
  | step hi _ ih =>
    simpa only [singleton_union] using A.mul_good (disjoint_singleton_left.mpr hi) (hf _) ih

/-- Two fresh labels can be inserted in either order. -/
private lemma swap {i j : ι} (d : i ≠ j) (hi : i ∉ s) (hj : j ∉ s) (hx : A.good s x)
    (a b : α) (ha : A.good {i} a) (hb : A.good {j} b) :
    A.mul {i} (insert j s) a (A.mul {j} s b x) =
      A.mul {j} (insert i s) b (A.mul {i} s a x) := by
  have ij := disjoint_singleton.mpr d
  have di := disjoint_singleton_left.mpr hi
  have dj := disjoint_singleton_left.mpr hj
  rw [← singleton_union, ← singleton_union, ← A.assoc ij di dj ha hb hx,
    A.comm ij ha hb, union_comm {i} {j}, A.assoc ij.symm dj di hb ha hx]

include hf in
/-- Move a specified label to the outside of a product. -/
private lemma Built.split (h : A.Built f s x) {i : ι} (hi : i ∈ s) :
    ∃ y, A.Built f (s.erase i) y ∧ x = A.mul {i} (s.erase i) (f i) y := by
  induction h with
  | empty => exact absurd hi (notMem_empty _)
  | @step j s x hj h ih =>
    rcases mem_insert.mp hi with rfl | hi
    · rw [erase_insert hj]
      exact ⟨_, h, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := ih hi
      have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
      have hj' : j ∉ s.erase i := fun e => hj (erase_subset _ _ e)
      rw [erase_insert_of_ne ne]
      refine ⟨_, .step hj' hy, ?_⟩
      simpa only [insert_erase hi] using
        swap ne hj' (notMem_erase i s) (hy.good hf) _ _ (hf j) (hf i)

variable (A)

/-- Assemble a compatible family extending singleton values. -/
public theorem assemble (f : ι → α) (hf : ∀ i, A.good {i} (f i))
    : ∃ F : Finset ι → α,
      (∀ s, A.good s (F s)) ∧ F ∅ = A.unit ∧ (∀ i, F {i} = f i)
        ∧ (∀ {s t}, Disjoint s t → F (s ∪ t) = A.mul s t (F s) (F t)) := by
  have unique (s : Finset ι) : ∃! x, A.Built f s x := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨_, .empty, ?_⟩
      intro x h
      generalize he : (∅ : Finset ι) = s at h
      cases h with
      | empty => rfl
      | step => exact (insert_ne_empty _ _ he.symm).elim
    | @insert i s hi ih =>
      obtain ⟨x, hx, uniq⟩ := ih
      refine ⟨_, .step hi hx, fun y hy => ?_⟩
      have split := hy.split hf (mem_insert_self i s)
      rw [erase_insert hi] at split
      obtain ⟨z, hz, rfl⟩ := split
      rw [uniq z hz]
  choose F built using fun s => (unique s).exists
  have good s := (built s).good hf
  have empty : F ∅ = A.unit := (unique ∅).unique (built ∅) .empty
  have step {i s} (hi : i ∉ s) : F (insert i s) = A.mul {i} s (f i) (F s) :=
    (unique _).unique (built _) (.step hi (built s))
  refine ⟨F, good, empty, ?_, ?_⟩
  · intro i
    rw [← Finset.insert_empty, step (notMem_empty _), empty,
      A.comm (disjoint_empty_right _) (hf i) A.unit_good, A.unit_mul (hf i)]
  · intro s t d
    induction s using Finset.induction_on with
    | empty => rw [empty_union, empty, A.unit_mul (good t)]
    | @insert i s hi ih =>
      obtain ⟨hit, dst⟩ := disjoint_insert_left.mp d
      have fresh : i ∉ s ∪ t := by simp [hi, hit]
      rw [insert_union, step fresh, ih dst, step hi,
        ← A.assoc (disjoint_singleton_left.mpr hi) (disjoint_singleton_left.mpr hit)
          dst (hf i) (good s) (good t), singleton_union]

end Assembly
end OAI.NumberTheory.BSD.RADCOM.WeaveAux
