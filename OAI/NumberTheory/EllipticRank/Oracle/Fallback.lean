/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Oracle.Spec
import OAI.NumberTheory.EllipticRank.Particle.Ready

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

theorem approx_exists {ι : Type u} (p : ι → Prop) (f : ι → ℝ)
    {ε : ℝ} (he : 0 < ε) (h : ∃ x, p x) (b : ∃ y, ∀ x, p x → f x ≤ y) :
    ∃ x, p x ∧ ∀ y, p y → f y ≤ f x + ε := by
  let s := {r | ∃ x, p x ∧ f x = r}
  have h₁ : s.Nonempty :=
    let ⟨x,hx⟩ := h
    ⟨f x, x,hx,rfl⟩
  have h₂ : BddAbove s := by
    obtain ⟨y,hy⟩ := b
    refine ⟨y,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hy t ht
  obtain ⟨r,⟨x,hx,rfl⟩,hx'⟩ := exists_lt_of_lt_csSup h₁ (sub_lt_self (sSup s) he)
  exact ⟨x,hx,fun y hy => (le_csSup h₂ ⟨y,hy,rfl⟩).trans (sub_lt_iff_lt_add.mp hx').le⟩

def blank : Worlds := ★((∅ : World))

theorem optimizeBlank (ε : ℝˢ) (he : 0 < ε) :
    ∃ p : Menu ⟶ᵢ Read,
      ∀ m : Menu, (∃ f, f ∈ m) → (∃ y, ∀ f ∈ m, f blank ≤ y) →
        p m ∈ m ∧ ∀ f ∈ m, f blank ≤ p m blank + ε := by

  unfold blank
  standardize with he
  classical
  have h (m : Reader → Prop) :
      ∃ g : Reader, (∃ f, m f) → (∃ y, ∀ f, m f → f ∅ ≤ y) →
        m g ∧ ∀ f, m f → f ∅ ≤ g ∅ + ε := by
    by_cases a : (∃ f, m f) ∧ (∃ y, ∀ f, m f → f ∅ ≤ y)
    · obtain ⟨x,h⟩ := approx_exists _ (fun f => f ∅) he a.1 a.2
      exact ⟨x,fun _ _ => h⟩
    exact ⟨0,fun h g => (a ⟨h,g⟩).elim⟩
  exact Classical.skolem.mp h

theorem has : ∃ ω : Observer Ready, Spec ω := by
  have h := ready
  rw [eq_true h]
  exact h

end Oracle
end OAI.NumberTheory.RankCircuits.NSA
