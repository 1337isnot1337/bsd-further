/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! ## Layout subrectangles -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S I K X Y : Type} {L : Layout S X}

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

/-- A set closed under pasting when nonempty. -/
def Rectangle (L : Layout S X) (s : Set X) : Prop :=
  s.Nonempty → ∀ x, (∀ a, ∃ y ∈ s, L.rel a x y) → x ∈ s

namespace Rectangle
variable {s : Set X}

/-- Inherited layout. -/
def layout (h : L.Rectangle s) : Layout S s where
  rel a x y := L.rel a x y
  equivalence _ := ⟨fun _ => L.refl _ _, fun h => L.symm h, fun h g => L.trans h g⟩
  separate g := Subtype.ext (L.separate g)
  glue x f := by
    obtain ⟨y, hy⟩ := L.glue x (fun a => f a)
    exact ⟨⟨y, h ⟨x, x.property⟩ y (fun a => ⟨f a, (f a).property, hy a⟩)⟩, hy⟩

lemma local_val (h : L.Rectangle s) : h.layout.Local L Subtype.val := fun _ _ _ => id

end Rectangle
end OAI.NumberTheory.Transcendence.Tensor.Layout
