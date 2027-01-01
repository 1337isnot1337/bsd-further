/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.SumRel
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Choose

/-!
# Comparisons in a common context

A catalyst is a fixed summand present on both sides. Each replacement leaves it
available for the next one. Only the selected comparisons need to hold in every
additional context. The relation itself need not respect translation.
-/

public section

namespace OAI.NumberTheory.ContextComparison

variable {ι M C : Type*} [AddCommMonoid M] [AddCommMonoid C]

section
variable (R : M → M → C → Prop)
  (refl : ∀ a, R a a 0)
  (trans : ∀ {a b d r t}, R a b r → R b d t → R a d (r + t))

include trans in
/-- First carry the unused input, then carry the completed output. -/
theorem add {x y u v c : M} {r t : C}
    (h : ∀ z, R (x + c + z) (y + c + z) r)
    (k : ∀ z, R (u + c + z) (v + c + z) t) (z : M) :
    R (x + u + c + z) (y + v + c + z) (r + t) := by
  have first := h (u + z)
  have second := k (y + z)
  simp only [add_comm, add_left_comm] at first second
  simpa only [add_assoc, add_comm, add_left_comm] using trans first second

include refl trans

/-- All the terms use the same catalyst. Only the costs are summed. -/
theorem sum (s : Finset ι) (x y : ι → M) (r : ι → C) (c : M)
    (h : ∀ i ∈ s, ∀ z, R (x i + c + z) (y i + c + z) (r i)) (z : M) :
    R ((∑ i ∈ s, x i) + c + z) ((∑ i ∈ s, y i) + c + z) (∑ i ∈ s, r i) :=
  sum_sum_sum_rel (R := fun a b t => ∀ w, R (a + c + w) (b + c + w) t)
    (f := x) (g := y) (k := r) (fun _ => refl _) (fun p q => add R trans p q) h z

/-- Repeating a comparison does not multiply the catalyst. -/
theorem nsmul {x y c : M} {r : C}
    (h : ∀ z, R (x + c + z) (y + c + z) r) (n : ℕ) (z : M) :
    R (n • x + c + z) (n • y + c + z) (n • r) := by
  simpa only [Finset.sum_const, Finset.card_range] using
    sum R refl trans (Finset.range n) (fun _ => x) (fun _ => y) (fun _ => r) c
      (fun _ _ => h) z

theorem nsmul_zero_catalyst {x y : M} {r : C}
    (h : ∀ z, R (x + z) (y + z) r) (n : ℕ) (z : M) :
    R (n • x + z) (n • y + z) (n • r) := by
  simpa only [add_zero] using
    nsmul R refl trans (x := x) (y := y) (c := 0) (r := r)
      (by simpa only [add_zero] using h) n z

/-- Testing single copies is equivalent to testing every vector of multiplicities. -/
theorem fixed_catalyst_iff (s : Finset ι) (x y : ι → M) (r : ι → C) (c : M) :
    (∀ i ∈ s, ∀ z, R (x i + c + z) (y i + c + z) (r i)) ↔
      ∀ (n : ι → ℕ) z, R ((∑ i ∈ s, n i • x i) + c + z)
        ((∑ i ∈ s, n i • y i) + c + z) (∑ i ∈ s, n i • r i) := by
  classical
  constructor
  · intro h n
    exact sum R refl trans s (fun i => n i • x i) (fun i => n i • y i)
      (fun i => n i • r i) c (fun i hi => nsmul R refl trans (h i hi) (n i))
  · intro h i hi z
    simpa [ite_smul, one_nsmul, hi] using h (fun j => if i = j then 1 else 0) z

/-- Sum the individual witnesses once. For each replacement, all the other
witnesses are part of the additional context. -/
theorem common_catalyst_iff (s : Finset ι) (x y : ι → M) (r : ι → C) :
    (∀ i ∈ s, ∃ c, ∀ z, R (x i + c + z) (y i + c + z) (r i)) ↔
      ∃ c, ∀ (n : ι → ℕ) z, R ((∑ i ∈ s, n i • x i) + c + z)
        ((∑ i ∈ s, n i • y i) + c + z) (∑ i ∈ s, n i • r i) := by
  classical
  constructor
  · intro h
    choose! c hc using h
    refine ⟨∑ i ∈ s, c i, (fixed_catalyst_iff R refl trans s x y r _).mp ?_⟩
    intro i hi z
    rw [← s.add_sum_erase c hi]
    simpa only [add_assoc] using hc i hi ((∑ j ∈ s.erase i, c j) + z)
  · rintro ⟨c, h⟩ i hi
    exact ⟨c, (fixed_catalyst_iff R refl trans s x y r c).mpr h i hi⟩

end

/-- A contextual comparison of values, with no cost to record. -/
theorem nsmul_le {P : Type*} [Preorder P] (p : M → P) {x y c : M}
    (h : ∀ z, p (x + c + z) ≤ p (y + c + z)) (n : ℕ) (z : M) :
    p (n • x + c + z) ≤ p (n • y + c + z) :=
  nsmul (fun a b (_ : ℕ) => p a ≤ p b) (fun _ => le_rfl) (fun f g => f.trans g)
    (r := 0) h n z

section Joins

variable {L : Type*} [SemilatticeSup L]

/-- Locally, finite joins are sums with identity ⊥. -/
private abbrev joinMonoid (L : Type*) [SemilatticeSup L] [OrderBot L] : AddCommMonoid L where
  zero := ⊥
  add := (· ⊔ ·)
  add_assoc := sup_assoc
  add_comm := sup_comm
  add_zero := sup_bot_eq
  zero_add := bot_sup_eq
  nsmul := @nsmulRec L ⟨⊥⟩ ⟨(· ⊔ ·)⟩

/-- Two contextual changes compose under join, keeping the final context arbitrary. -/
theorem sup [OrderBot L] (R : L → L → C → Prop)
    (trans : ∀ {a b d r t}, R a b r → R b d t → R a d (r + t))
    {x y u v : L} {r t : C}
    (h : ∀ z, R (x ⊔ z) (y ⊔ z) r) (k : ∀ z, R (u ⊔ z) (v ⊔ z) t) (z : L) :
    R (x ⊔ u ⊔ z) (y ⊔ v ⊔ z) (r + t) := by
  let _ := joinMonoid L
  have step := add R trans (x := x) (y := y) (u := u) (v := v) (c := 0) (r := r) (t := t)
  simp only [add_zero] at step
  exact step h k z

/-- Aggregate changes already known to compose under join. -/
theorem sup_sum_rel [OrderBot L] {R : L → L → C → Prop}
    (zero : R ⊥ ⊥ 0)
    (merge : ∀ {x y u v r t}, R x y r → R u v t → R (x ⊔ u) (y ⊔ v) (r + t))
    {s : Finset ι} {x y : ι → L} {r : ι → C}
    (h : ∀ i ∈ s, R (x i) (y i) (r i)) :
    R (s.sup x) (s.sup y) (∑ i ∈ s, r i) := by
  let _ := joinMonoid L
  exact sum_sum_sum_rel (R := R) (f := x) (g := y) (k := r) zero
    (fun p q => merge p q) h

variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] (p : L → G)

/-- Exactly when the context y realizes the largest difference between x and y. -/
theorem join_bound_iff [OrderBot L] :
    (Monotone p ∧ ∀ x y z, y ≤ z → p (x ⊔ z) - p z ≤ p (x ⊔ y) - p y) ↔
      ∀ x y r, (∀ z, p (x ⊔ z) ≤ p (y ⊔ z) + r) ↔ p (x ⊔ y) - p y ≤ r := by
  constructor
  · rintro ⟨mono, diminishing⟩ x y r
    constructor
    · intro h
      simpa only [sup_idem, sub_le_iff_le_add'] using h y
    · intro bound z
      have step := (diminishing x y (y ⊔ z) le_sup_left).trans bound
      exact (mono (sup_le_sup_left le_sup_right x)).trans (sub_le_iff_le_add'.mp step)
  · intro h
    have worst (x y z : L) := (h x y _).mpr le_rfl z
    constructor
    · intro x y hxy
      simpa [sup_eq_right.mpr hxy] using worst x y ⊥
    · intro x y z hyz
      rw [sub_le_iff_le_add']
      simpa only [sup_eq_right.mpr hyz] using worst x y z

/-- Diminishing returns alone bound the gain over a fixed base. A nonempty
family needs no bottom element. Diminishing returns imply monotonicity.
For y ≤ z, taking the increment z at both bases gives 0 ≤ p z - p y. -/
theorem gap_sup'_le_sum
    (diminishing : ∀ x y z, y ≤ z → p (x ⊔ z) - p z ≤ p (x ⊔ y) - p y)
    {s : Finset ι} (hs : s.Nonempty) (x : ι → L) (y : L) :
    p (s.sup' hs x ⊔ y) - p y ≤ ∑ i ∈ s, (p (x i ⊔ y) - p y) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => rw [Finset.sup'_singleton, Finset.sum_singleton]
  | cons i s hi hs ih =>
    rw [Finset.sup'_cons hs, Finset.sum_cons hi, sup_assoc]
    have step := diminishing (x i) y (s.sup' hs x ⊔ y) le_sup_right
    simpa only [sub_add_sub_cancel] using add_le_add step ih

/-- The empty join adds nothing to the base. -/
theorem gap_sup_le_sum [OrderBot L]
    (diminishing : ∀ x y z, y ≤ z → p (x ⊔ z) - p z ≤ p (x ⊔ y) - p y)
    (s : Finset ι) (x : ι → L) (y : L) :
    p (s.sup x ⊔ y) - p y ≤ ∑ i ∈ s, (p (x i ⊔ y) - p y) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  rw [← Finset.sup'_eq_sup hs]
  exact gap_sup'_le_sum p diminishing hs x y

end Joins

end OAI.NumberTheory.ContextComparison
