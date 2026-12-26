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

/-- Fixing cardinality and energy costs only a polynomial factor in dimension. -/
def shell (s : State) := (s.card, weight s)

theorem wide (H : ℕ) :
    ∃ k, (states H).card ≤ (H + 1) ^ 2 * ((states H).filter (shell · = k)).card := by
  let R := range (H + 1) ×ˢ range (H + 1)
  obtain ⟨k, _, hk⟩ := exists_max_image R
    (fun k => ((states H).filter (shell · = k)).card) (by simp [R])
  have hc : Set.MapsTo shell (↑(states H) : Set State) (↑R : Set (ℕ × ℕ)) := by
    intro S h
    have le := Int.ofNat_le.mp (mem_states.mp h)
    simpa [R, shell] using And.intro ((card_le_weight S).trans le) le
  refine ⟨k, ?_⟩
  rw [card_eq_sum_card_fiberwise hc]
  simpa [R, sq] using sum_le_sum hk

noncomputable def level (H : ℕ) := (wide H).choose
noncomputable abbrev arity (H : ℕ) := (level H).1

abbrev Label (H : ℕ) := ↥((states H).filter (shell · = level H))

theorem card_label (H : ℕ) : (states H).card ≤ (H + 1) ^ 2 * Fintype.card (Label H) := by
  rw [Fintype.card_coe]
  exact (wide H).choose_spec

theorem label_arity {H : ℕ} (i : Label H) : i.val.card = arity H :=
  congrArg Prod.fst (mem_filter.mp i.property).2

theorem label_weight {H : ℕ} (i : Label H) : weight i.val = (level H).2 :=
  congrArg Prod.snd (mem_filter.mp i.property).2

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
