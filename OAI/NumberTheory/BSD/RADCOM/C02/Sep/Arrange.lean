/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Swap

/-!
# Repeating bounded boxes

Isomorphisms commuting stacking with concatenation.
Basic boundedness lemmas for boxes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.QBox
open Sep.Fare
open scoped Classical

variable {A B E F I J : Type}

section

variable [Fintype I]

lemma iso_stack_concat (x y : I → QBox A E) :
    (stack I (fun i => (x i).concat (y i))).Iso
      ((stack I x).concat (stack I y)) (.refl _) (.refl _) := by
  refine ⟨Equiv.sigmaSumDistrib _ _, ?_, ?_⟩ <;>
    rintro ⟨i,c | c⟩ <;> intros <;> rfl

lemma iso_repeat_concat (x y : QBox A E) :
    ((x.concat y).repeatOn I).Iso
      ((x.repeatOn I).concat (y.repeatOn I)) (.refl _) (.refl _) :=
  iso_stack_concat (fun _ => x) (fun _ => y)

end

lemma Good.repeatOn {x : QBox A E} (hx : x.Good) (I : Type) [Fintype I] :
    (x.repeatOn I).Good :=
  good_stack (fun _ => hx)

def Dull (x : QBox A E) : Prop := ∀ c, x.s c ≤ 0

structure Range (x : QBox A E) (m : ℝ) : Prop where
  dull : x.Dull
  spreads : x.Spreads m

variable {x y : QBox A E} {m : ℝ}

lemma Spreads.major (h : x.Spreads m) (b : ∀ c, y.s c ≤ m) : y ≤ x :=
  le_of_columns fun c => (h _).down (b c)

lemma Dull.concat (hx : x.Dull) (hy : y.Dull) : (x.concat y).Dull := by
  rintro (c|c)
  · exact hx _
  · exact hy _

lemma Dull.units (hx : x.Dull) [Fintype A] [Fintype E] : x ≤ units A E :=
  (spreads_units A E).major hx

lemma Range.good (h : x.Range m) : x.Good := ⟨_, h.spreads⟩

lemma range_units (A E : Type) [Fintype A] [Fintype E] : (units A E).Range 0 :=
  ⟨fun _ => le_rfl, spreads_units A E⟩

end OAI.NumberTheory.BSD.RADCOM.QBox
