/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Inv.API.Slots

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {α β : Type*} {A : Type*} [AddCommMonoid A]

/-- Multiset extension by summation. -/
def dot (f : α → A) : Multiset α →+ A where
  toFun b := (b.map f).sum
  map_zero' := by simp
  map_add' := by simp

@[simp]
theorem dot_singleton (f : α → A) (a : α) : dot f {a} = f a := by simp [dot]

@[simp]
theorem dot_cons (f : α → A) (a : α) (b : Multiset α) : dot f (a ::ₘ b) = f a + dot f b := by
  simp [dot]

theorem dot_map (f : β → A) (b : Multiset α) (g : α → β)
    : dot f (b.map g) = dot (fun x => f (g x)) b := by
  simp [dot]

theorem dot_add (f g : α → A) (b : Multiset α)
    : dot (fun x => f x + g x) b = dot f b + dot g b :=
  Multiset.sum_map_add

/-- A constant summand: mapping gives `replicate b.card a`, whose sum is `b.card • a`. -/
theorem dot_const (a : A) (b : Multiset α) : dot (fun _ => a) b = b.card • a := by
  simp [dot, Multiset.map_const', Multiset.sum_replicate]

@[simp]
theorem dot_bag (f : α → A) (l : SlotList α) : dot f l.bag = l.total f := (l.total_bag f).symm

variable {b : Multiset α} {f g : α → A}

theorem dot_congr (h : ∀ i ∈ b, f i = g i) : dot f b = dot g b :=
  congrArg Multiset.sum (Multiset.map_congr rfl h)

section order
variable [PartialOrder A] [IsOrderedAddMonoid A]

theorem dot_le (h : ∀ i ∈ b, f i ≤ g i) : dot f b ≤ dot g b :=
  Multiset.sum_map_le_sum_map f g h

theorem dot_nn (h : ∀ i ∈ b, 0 ≤ f i) : 0 ≤ dot f b := by
  simpa [dot_const] using dot_le (f := fun _ => 0) h

theorem dot_mono (h : ∀ i, 0 ≤ f i) : Monotone (dot f) := by
  intro b c le
  obtain ⟨d, rfl⟩ := exists_add_of_le le
  rw [map_add]
  exact le_add_of_nonneg_right (dot_nn (fun i _ => h i))

end order

variable (f g : α → ℝ) (b : Multiset α)

theorem dot_sub : dot (fun x => f x - g x) b = dot f b - dot g b :=
  Multiset.sum_map_sub

theorem dot_mul (r : ℝ) : dot (fun x => r * f x) b = r * dot f b :=
  Multiset.sum_map_mul_left

theorem dot_div (r : ℝ) : dot (fun x => f x / r) b = dot f b / r := by
  simp [div_eq_inv_mul, dot_mul]

end OAI.NumberTheory.EllipticRank.Inv.Palette
