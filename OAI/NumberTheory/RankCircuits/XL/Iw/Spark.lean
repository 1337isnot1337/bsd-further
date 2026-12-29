/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Grade
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable
  {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

variable {a b c : Multiset (Option ι)} {z v : H}

lemma degree_toFinsupp [DecidableEq ι] (a : Multiset ι) : a.toFinsupp.degree = a.card :=
  Multiset.toFinsupp_sum_eq a

/-- There are finitely many multisets of degree less than d over a finite alphabet. -/
lemma palette_finite [Finite ι] (d : ℕ) : {s : Multiset ι | s.card < d}.Finite := by
  classical
  simpa only [Set.preimage_ofPred_eq, degree_toFinsupp] using
    (Finsupp.finite_of_degree_lt (σ := ι) d).preimage Multiset.toFinsupp.injective.injOn

/--
A spark for a means: cool to degree |a| + 1 and only
the symbol at a can be nonzero in degree |a|.
-/
structure Spark (D : ι → End ℤ_[p] H) (a : Multiset (Option ι)) (x : H) : Prop where
  cool : Cool D (a.card + 1) x
  other : ∀ ⦃b : Multiset (Option ι)⦄, b.card = a.card → b ≠ a → ink D b x = 0

lemma Spark.lower (hx : Spark D (a+b) x) (gr : Grade D) :
    Spark D a (ink D b x) := by
  constructor
  · exact (hx.cool.tint b).mono (by rw [Multiset.card_add]; omega)
  · intro c hc hne
    rw [gr.fuse hx.cool c b (by rw [Multiset.card_add, hc])]
    exact hx.other (by simp [hc]) (by simpa using hne)

/-- Full leading jets in degrees < n. -/
def Fire (D : ι → End ℤ_[p] H) (n : ℕ) (M : Submodule ℤ_[p] H) : Prop :=
  ∀ a : Multiset (Option ι), a.card < n → ∀ x ∈ M, Cool D 1 x → ∃ y ∈ M, Spark D a y ∧ ink D a y = x

variable [Fintype ι]

/-- Graded lexicographic order on the multiplicities of the letters. -/
def beacon (a : Multiset ι) : DegLex (Fin (Fintype.card ι) →₀ ℕ) :=
  toDegLex (a.map (Fintype.equivFin ι)).toFinsupp

lemma beacon_add (a b : Multiset ι) : beacon (a + b) = beacon a + beacon b := by
  simp only [beacon, Multiset.map_add, Multiset.toFinsupp_add, toDegLex_add]

lemma beacon_inj : Function.Injective (beacon (ι := ι)) :=
  toDegLex.injective.comp
    (Multiset.toFinsupp.injective.comp (Multiset.map_injective (Fintype.equivFin ι).injective))

lemma beacon_lt {a b : Multiset ι} (h : a.card < b.card) : beacon a < beacon b := by
  apply Finsupp.DegLex.lt_iff.mpr
  left
  simpa only [beacon, ofDegLex_toDegLex, degree_toFinsupp, Multiset.card_map] using h

lemma card_beacon {a b : Multiset ι} (h : beacon a ≤ beacon b) : a.card ≤ b.card :=
  le_of_not_gt fun h' => h.not_gt (beacon_lt h')

lemma Spark.high (hx : Spark D a x) (h : beacon a < beacon b) : ink D b x = 0 := by
  rcases (card_beacon h.le).eq_or_lt with e|e
  · exact hx.other e.symm (fun he => h.ne (congrArg beacon he.symm))
  · exact hx.cool.blank b e

/-- Among vectors in P, minimize the largest nonzero symbol satisfying Q.
Each vector must have such a symbol and finite depth. -/
lemma minimal_leading_symbol (P : Set H) (Q : Multiset (Option ι) → Prop)
    (start : x ∈ P) (bounded : ∀ y ∈ P, ∃ k, Cool D k y)
    (nonzero : ∀ y ∈ P, ∃ a, Q a ∧ ink D a y ≠ 0) :
    ∃ a, Q a ∧ ∃ y ∈ P, ink D a y ≠ 0 ∧
      (∀ b, Q b → beacon a < beacon b → ink D b y = 0) ∧
      ∀ z ∈ P, ∃ b, Q b ∧ beacon a ≤ beacon b ∧ ink D b z ≠ 0 := by
  let support (y : P) := {a | Q a ∧ ink D a y.val ≠ 0}
  have finite (y : P) : (support y).Finite := by
    obtain ⟨k, hk⟩ := bounded _ y.property
    apply (palette_finite k).subset
    intro a ha
    exact lt_of_not_ge fun h => ha.2 (hk.blank a h)
  choose peak mem top using fun y : P =>
    Set.exists_max_image (support y) beacon (finite y) (nonzero _ y.property)
  -- Graded lexicographic order is well founded, even without a uniform depth bound.
  letI : Nonempty P := ⟨⟨x, start⟩⟩
  let y := Function.argmin (beacon ∘ peak)
  refine ⟨peak y, (mem y).1, y.val, y.property, (mem y).2, ?_, ?_⟩
  · intro b hb higher
    by_contra nz
    exact higher.not_ge (top y b ⟨hb, nz⟩)
  · intro z hz
    let w : P := ⟨z, hz⟩
    exact ⟨peak w, (mem w).1, Function.argmin_le (beacon ∘ peak) w, (mem w).2⟩

end OAI.NumberTheory.RankCircuits.XL.Iw
