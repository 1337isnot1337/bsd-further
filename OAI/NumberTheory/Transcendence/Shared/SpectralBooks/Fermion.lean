/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.Sort

/-! # State labels, channel dimensions and integral basis changes

Part of the shifted crossing proof.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/Fermion

/-! # The energy grading of integral fermionic states -/

namespace Fermion

open Finset

abbrev State := Finset ℕ

/-- Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)

theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2 * j + 1) (fun _ _ ↦ Nat.zero_le _) hi
  unfold weight
  omega

theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2 * j + 1) (fun i _ ↦ by omega)

/--
The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list.
-/
def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)

@[simp]
theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  apply mem_range.mpr
  exact (mode_lt_weight hi).trans_le (by omega)

@[simp]
theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by simp [weight]


/-- Restrict to one cardinality slice to use square determinants. This costs
only a polynomial factor in dimension. -/
theorem wide (H : ℕ) :
    ∃ k, (states H).card ≤ (H + 1) * ((states H).filter (·.card = k)).card := by
  obtain ⟨k, _, hk⟩ := exists_max_image (range (H + 1))
    (fun k => ((states H).filter (·.card = k)).card) (by simp)
  have hc : Set.MapsTo Finset.card (↑(states H) : Set State) (↑(range (H + 1)) : Set ℕ) := by
    intro S h
    exact mem_range.mpr (Nat.lt_succ_iff.mpr ((card_le_weight S).trans
      (Int.ofNat_le.mp (mem_states.mp h))))
  refine ⟨k, ?_⟩
  rw [card_eq_sum_card_fiberwise hc]
  simpa using sum_le_sum hk

noncomputable def arity (H : ℕ) := (wide H).choose

abbrev Label (H : ℕ) := ↥((states H).filter (·.card = arity H))

theorem card_label (H : ℕ) : (states H).card ≤ (H + 1) * Fintype.card (Label H) := by
  rw [Fintype.card_coe]
  exact (wide H).choose_spec

theorem label_arity {H : ℕ} (i : Label H) : i.val.card = arity H := (mem_filter.mp i.property).2

theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H :=
  Int.ofNat_le.mp (mem_states.mp (mem_filter.mp i.property).1)

end Fermion

end

section -- Fermion/FermionFactor

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

/-- A pair of integral factorizations on the two transverse flattenings. -/
structure Factors (I A P M : Type*) where
  plusLeft : I → A → P → ℤ
  plusRight : I → A → P → ℤ
  minusLeft : I → A → M → ℤ
  minusRight : I → A → M → ℤ

def Factors.entry
    {I A P M : Type*} [Fintype P] [Fintype M] (F : Factors I A P M) (i j : I) (α β : A)
    : ℤ :=
  (∑ k, F.plusLeft i α k * F.plusRight j β k) + ∑ k, F.minusLeft i β k * F.minusRight j α k

variable {I J A P M : Type*}

/-- Independent integral changes of basis on the two ends of the first wire
preserve both channel dimensions. -/


def Factors.pull (F : Factors I A P M) (s : J → Finset I) (l r : J → I → ℤ) :
    Factors J A P M where
  plusLeft i a t := ∑ x ∈ s i, l i x * F.plusLeft x a t
  plusRight j b t := ∑ y ∈ s j, r j y * F.plusRight y b t
  minusLeft i b t := ∑ x ∈ s i, l i x * F.minusLeft x b t
  minusRight j a t := ∑ y ∈ s j, r j y * F.minusRight y a t

theorem Factors.pull_entry [Fintype P] [Fintype M] (F : Factors I A P M)
    (s : J → Finset I) (l r : J → I → ℤ) (i j : J) (a b : A) :
    (F.pull s l r).entry i j a b =
    ∑ x ∈ s i, ∑ y ∈ s j, l i x * r j y * F.entry x y a b := by
  simp only [pull, entry, sum_mul_sum]
  simp only [mul_add, mul_sum, sum_add_distrib]
  congr 1 <;> rw [sum_comm] <;> apply sum_congr rfl <;> intro x _ <;> rw [sum_comm]
  all_goals exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..

/--
The scalar product of two truncated Pascal rows is the symmetric
binomial coefficient of their indices.
-/
theorem pascal_gram_entry {N i j : ℕ} (hi : i < N)
    : (∑ k ∈ range N, (i.choose k : ℤ) * (j.choose k : ℤ)) = ((i + j).choose i : ℤ) := by
  have hN
      : (∑ k ∈ range N, i.choose k * j.choose k) = ∑ k ∈ range (i+1), i.choose k * j.choose k := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono hi) <;> simp_all [Nat.choose_eq_zero_of_lt]
  exact_mod_cast hN.trans (by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), mul_comm])


theorem weight_enumeration (S : Finset ℕ) {k : ℕ} (h : S.card = k)
    : weight S = ∑ i : Fin k, (2 * S.orderEmbOfFin h i + 1) := by
  calc
    weight S = ∑ j ∈ univ.map (S.orderEmbOfFin h).toEmbedding, (2*j + 1) := by
      rw [S.map_orderEmbOfFin_univ]
      rfl
    _ = _ := sum_map _ _ _

end Fermion
end
end
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
