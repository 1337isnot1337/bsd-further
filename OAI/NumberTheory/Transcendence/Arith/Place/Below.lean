/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Sets of places above finite primes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField
open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

/-- Finite places over `p`. -/
def pPlaces (p : ℕ) : Finset (FinPlace K) :=
  (FinPlace.finite_resPrime K p).toFinset

variable {K}

@[simp] lemma mem_pPlaces {v : FinPlace K} {p : ℕ} :
    v ∈ pPlaces K p ↔ v.resPrime.val = p :=
  Set.Finite.mem_toFinset _

variable (K) in
lemma card_pPlaces_le (p : ℕ) [Fact p.Prime] : (pPlaces K p).card ≤ Module.finrank ℚ K := by
  rw [← Embeddings.card K (PadicAlgCl p), ← Finset.card_univ]
  refine Finset.card_le_card_of_surjOn (fun σ => (PPlace.ofEmb σ).val) fun v hv => ?_
  let w : PPlace K p := ⟨v, mem_pPlaces.mp hv⟩
  have h : 0 < Nat.card {σ : K →+* PadicAlgCl p // PPlace.ofHom p σ = w} := by
    rw [w.card_fiber]
    exact w.val.deg_pos
  obtain ⟨σ⟩ := Finite.card_pos_iff.mp h
  exact ⟨σ.val, Finset.mem_univ _, congrArg Subtype.val σ.property⟩

end OAI.NumberTheory.Transcendence.Arith
