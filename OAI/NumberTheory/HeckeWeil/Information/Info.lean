/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Information.Law
import OAI.NumberTheory.RankCircuits.Leaf.Fano

/-!
# Information inequalities

The entropy of an observation is the entropy of its law, so the bounds are those of
`RankCircuits.Leaf`.
-/

public section

namespace OAI.NumberTheory.HeckeWeil.Information

open Finset Real RankCircuits
open Leaf (Prob)
open scoped BigOperators Classical

section
variable {A α : Type*} [Finite A] [Nonempty A]

private lemma prob_eq_event (p : A → Prop) : prob p = (Leaf.unif A).event p := by
  let := Fintype.ofFinite A
  rw [prob_eq_expect, Prob.event_eq, Prob.avg_eq_sum, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, mul_sum]
  exact sum_congr rfl fun a _ => by simp [Nat.card_eq_fintype_card]

/-- The entropy of an observation is the entropy of its law. -/
private lemma info_eq_H (f : A → α) : info f = Leaf.H f := by
  let := Fintype.ofFinite A
  rw [info_eq_expect, Leaf.H, Prob.entropy, Leaf.law, Prob.avg_map, Prob.avg_eq_sum,
    Fintype.expect_eq_sum_div_card]
  simp [mass, prob_eq_event, Prob.mass_map, Nat.card_eq_fintype_card, div_eq_inv_mul, mul_sum]

lemma info_le_log_card (f : A → α) {s : Finset α} (hs : ∀ a, f a ∈ s) :
    info f ≤ log s.card := by
  have h : Leaf.Factors f (fun a => (⟨f a, hs a⟩ : s)) := fun _ _ e => congrArg Subtype.val e
  simpa [info_eq_H] using h.H_le.trans (Leaf.H_le_log_card _)

end

/-- Sparse-output bound with square-root loss. -/
lemma info_le_sqrt {A α : Type} [Finite A] [Nonempty A] [Finite α] (f : A → α) (i : α) :
    let p := prob (fun a => f a ≠ i)
    info f ≤ 2 * √p + p * log (Nat.card α) := by
  have : Nonempty α := ⟨i⟩
  -- Record `f` only where it differs from `i`.
  let g a := if f a = i then none else some (f a)
  have h : Leaf.Factors f g := fun a b e => by dsimp only [g] at e; split_ifs at e <;> simp_all
  have b := (Leaf.law g).sparse_entropy (x := prob fun a => f a ≠ i) (by
    rw [prob_eq_event, Leaf.law, Prob.event_map]; congr; funext a; simp [g])
  rw [info_eq_H]
  exact h.H_le.trans (b.trans_eq (by ring))

end OAI.NumberTheory.HeckeWeil.Information
