/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Venue
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

/-!
# Divisibility needed for venues on countably many colors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

/-- Infinite divisibility property (we prove it via saturation). -/
def Tail (C : Sheet) [C.Tensor] [C.Length] : Prop :=
  ∀ E : ℕ → C.Ob, (∀ i, 0 < (E i).rk) →
  ∃ F : ℕ → C.Ob, 0 < (F 0).rk ∧ ∀ i, ∃ a : C.Arr,
    (a :ₒ E i * F (i + 1) ⟶ F i) ∧ a.Iso

end OAI.NumberTheory.BSD.RADCOM.Split
