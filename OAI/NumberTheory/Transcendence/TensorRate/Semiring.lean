/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.Basic
public import OAI.NumberTheory.Transcendence.TensorRate.Layout

/-!
# The tensor semiring

Encoding "up to mutual restriction" and the spectrum definition.
Tokens are tensors up to that relation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate

open Tensor
open OAI.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

def mutualSetoid (K S : Type) [Field K] : Setoid (Obj K S) where
  r x y := x.Res y ∧ y.Res x
  iseqv := ⟨fun _ => ⟨.refl _,.refl _⟩, And.symm,
    fun h h' => ⟨h.1.trans h'.1,h'.2.trans h.2⟩⟩

def TensorClass (K S : Type) [Field K] := Quotient (mutualSetoid K S)

def tensorClass : Obj K S → TensorClass K S := Quotient.mk _

section Disjoint

/-! The literal direct sum on coordinate arrays:
alphabet at each site the tagged disjoint union of alphabets.
Data `block`: the special case with tags all j.
-/

variable {J : Type} (A : J → S → Type)

def embedBlock (j : J) (x : ∀ s, A j s) : ∀ s, Σ j, A j s :=
  fun s => ⟨j, x s⟩

def block (j : J) (t : (∀ s, A j s) → K) :
    (∀ s, Σ j, A j s) → K :=
  Function.extend (embedBlock A j) t 0

end Disjoint

/-- Blocking distinct summands gives readable pieces; padding a summand
doesn't change its token. -/
structure ReadingRules (K S : Type) [Field K] [Finite S] : Prop where
  embed {J : Type} (A : J → S → Type) (j : J) (t : (∀ s, A j s) → K) :
    (∀ x, block A j t (embedBlock A j x) = t x) ∧
    (∀ y ∉ Set.range (embedBlock A j), block A j t y = 0)
  pad {J : Type} [Finite J] (A : J → S → Type) [∀ j s, Finite (A j s)]
    (j : J) (t : (∀ s, A j s) → K) :
    tensorClass (Raw.of (cart _) (block A j t)).obj = tensorClass (Raw.of (cart _) t).obj
  reads {J : Type} (A : J → S → Type) (t : ∀ j, (∀ s, A j s) → K) (s : S) :
    Reads (cart _) (fun j => block A j (t j)) s
  exists_rep {J : Type} [Finite J] (x : J → TensorClass K S) :
    ∃ (X : Type) (_ : Finite X) (L : Layout S X) (t : J → X → K),
      (∀ s, Reads L t s) ∧ ∀ j, tensorClass (Raw.of L (t j)).obj = x j

end OAI.NumberTheory.Transcendence.TensorRate
