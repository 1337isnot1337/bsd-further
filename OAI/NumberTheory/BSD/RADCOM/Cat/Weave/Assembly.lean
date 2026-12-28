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

/-- The recursor only needs to supply a product for multisets without repeats. -/
private def Product (m : Multiset ι) :=
  ∀ h : m.Nodup, {x : α // A.good ⟨m, h⟩ x}

variable {A} {f : ι → α} {s : Finset ι} {x : α}

/-- Products on equal multisets agree if their values agree. -/
private lemma Product.ext {m n : Multiset ι} (e : m = n) {p : A.Product m} {q : A.Product n}
    (h : ∀ hm hn, (p hm).val = (q hn).val) : HEq p q := by
  subst n
  apply heq_of_eq
  exact funext fun hm => Subtype.ext (h hm hm)

/-- Adjoin a fresh label to a product. -/
private def adjoin (hf : ∀ i, A.good {i} (f i)) (i : ι) (m : Multiset ι) (p : A.Product m) :
    A.Product (i ::ₘ m) := fun h =>
  ⟨A.mul {i} ⟨m, h.of_cons⟩ (f i) (p h.of_cons).val, by
    rw [mk_cons, cons_eq_insert, ← singleton_union]
    exact A.mul_good (disjoint_singleton_left.mpr h.notMem) (hf i) (p h.of_cons).property⟩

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

variable (A)

/-- Assemble a compatible family extending singleton values. -/
public theorem assemble (f : ι → α) (hf : ∀ i, A.good {i} (f i))
    : ∃ F : Finset ι → α,
      (∀ s, A.good s (F s)) ∧ F ∅ = A.unit ∧ (∀ i, F {i} = f i)
        ∧ (∀ {s t}, Disjoint s t → F (s ∪ t) = A.mul s t (F s) (F t)) := by
  -- A finset is a multiset without repeats. To define its product by recursion,
  -- it suffices to show that swapping two successive insertions preserves the value.
  let prod (m : Multiset ι) : A.Product m :=
    m.recOn (C := A.Product) (fun _ => ⟨A.unit, A.unit_good⟩) (adjoin hf) (by
      intro i j t p
      apply Product.ext (Multiset.cons_swap i j t)
      intro h k
      have ne : i ≠ j := fun e => h.notMem (Multiset.mem_cons.mpr (.inl e))
      simp only [adjoin, mk_cons, cons_eq_insert]
      have ht := h.of_cons.of_cons
      exact swap (s := ⟨t, ht⟩) ne k.of_cons.notMem h.of_cons.notMem
        (p ht).property (f i) (f j) (hf i) (hf j))
  let F (s : Finset ι) := (prod s.val s.nodup).val
  have good (s) : A.good s (F s) := (prod s.val s.nodup).property
  have empty : F ∅ = A.unit := rfl
  have step {i s} (hi : i ∉ s) : F (insert i s) = A.mul {i} s (f i) (F s) := by
    rw [← cons_eq_insert i s hi]
    change (prod (i ::ₘ s.val) (s.nodup.cons hi)).val = _
    simp only [prod, Multiset.recOn_cons, adjoin, F]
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
