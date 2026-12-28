/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Coffer.Stock
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Funding powers and substituting the vault alphabet
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical

variable {K S T : Type} [Field K] [NumberField K] [Ports K] {I : Type*}

open Filter
open scoped Pointwise

/-- Bonds uniformly across a menu. -/
def Fund (P : Policy K S I) (U : Set (Obj K S)) (a : ℝ) (b : I → ℝ) : Prop := ∀ x ∈ U, Bond P x a b

namespace Fund

variable {P : Policy K S I} {U V : Set (Obj K S)}
variable {a a' : ℝ} {b b' : I → ℝ}

lemma singleton {x : Obj K S} (h : Bond P x a b) : Fund P {x} a b := by
  rintro _ rfl
  exact h

lemma mono (h : Fund P U a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    Fund P U a' b' :=
  fun _ hx => (h _ hx).mono ha hb

lemma mul (h : Fund P U a b) (k : Fund P V a' b') :
    Fund P (U * V) (a + a') (fun i => b i + b' i) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (h _ hx).mul (k _ hy)

lemma pow (h : Fund P U a b) (n : ℕ) :
    Fund P (U ^ n) (n * a) (fun i => n * b i) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Set.mem_pow_iff_prod.mp hy
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Bond.prod (P := P) Finset.univ x (fun _ => a) (fun _ => b) (fun j _ => h _ (hx j))

/-- Substitute a complete vault alphabet before selecting a finite
set of letters. This avoids having to bound the number of vaults
used to span arbitrary products of a fixed collection of letters. -/
lemma pad [Finite S] {x : Obj K S} {J : ℕ} {δ : ℝ}
    (hj : 0 < J) (h : Fund P U (J * (a - δ)) (fun i => J * b i))
    (buy : AsymptoticSpan (x ^ J) U)
    (complete : Complete (P.paid (J * a) (J * δ) (fun i => J * b i))) (hd : 0 < δ)
    {c : ℝ} (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Alpha K S, A.Finite ∧ A ⊆ P.paid a δ b ∧
      ∀ᶠ n in atTop,
        DualBound (Words A (J * n)) (c * (J * n : ℕ)) (ε * (J * n : ℕ)) (x ^ (J * n)) := by
  have rate := (buy_iff.mp buy).substitute complete Nat.one_pos fun m y hy hm => by
    obtain ⟨z, hz, rel⟩ := hy
    refine Bond.rate complete hm (by positivity) ?_
    rw [← mul_sub]
    exact (h.pow m z hz).res rel
  obtain ⟨B, fb, hb, yes⟩ := rate (c * J) (by positivity) (ε * J) (by positivity)
  refine ⟨TensorPrice.pad J B, fb.image _, ?_, yes.mono ?_⟩
  · rintro _ ⟨⟨m, z⟩, hz, rfl⟩
    simpa only [Policy.paid, Set.mem_ofPred, Nat.cast_mul, mul_assoc,
      mul_left_comm (↑J : ℝ) (↑m : ℝ)] using hb hz
  · intro n t
    rw [pow_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc ε]
    rw [one_mul, zero_add] at t
    exact t.mono (words_pad hj) le_rfl le_rfl

end Fund

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
