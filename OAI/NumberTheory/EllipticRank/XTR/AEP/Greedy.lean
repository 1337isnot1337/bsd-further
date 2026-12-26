/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.XTR.AEP.Couple

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.AEP
open Equiv
open scoped Classical
open Leaf

variable {A B : Type} [Finite A] [Finite B] [Nonempty B]

/-- Sampling when bad mass small. -/
lemma sampler (p : Prob A) (bad : A → Prop) {δ : ℝ} (pos : 0 ≤ δ)
    (large : ∀ a, ¬bad a → 1 ≤ δ * p.mass a * Nat.card B) :
    ∃ g : B → A, p.tv (law g) ≤ δ + p.event bad := by
  obtain ⟨g,h⟩ := p.exists_sample (P := B)
  refine ⟨g, p.tv_le_bad _ _ pos (fun a ha => ?_)⟩
  rw [mass_law_card,le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos)]
  have k := (Nat.lt_floor_add_one (p.mass a * Nat.card B)).le
  have r := (Nat.cast_le (α := ℝ)).mpr (h a)
  linarith [large a ha]

open Finset

private def load (p : Prob A) (s : Finset A) (f : A → B) (b : B) :=
  p.event fun a => a ∈ s ∧ f a = b

omit [Finite A] in
private lemma greedy (p : Prob A) {r : ℝ} (pos : 0 ≤ r)
    (s : Finset A) (ok : ∀ a ∈ s, p.mass a ≤ r) :
    ∃ f : A → B, ∀ b c, load p s f b ≤ load p s f c + r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary _, by simpa [load, Prob.event]⟩
  | @insert a s ha ih =>
    obtain ⟨f, h⟩ := ih (fun x hx => ok x (mem_insert_of_mem hx))
    -- Put the next atom in a lightest bin.
    obtain ⟨d, lightest⟩ := Finite.exists_min (load p s f)
    let g x := if x = a then d else f x
    have update b :
        load p (insert a s) g b = p.event (fun x => x = a ∧ d = b) + load p s f b := by
      unfold load Prob.event
      rw [← Prob.avg_add]
      apply p.avg_congr
      intro x
      by_cases hx : x = a <;> simp [g, hx, ha]
    refine ⟨g, fun b c => ?_⟩
    rw [update, update]
    have nn := p.event_nonneg (fun x => x = a ∧ d = c)
    by_cases hd : d = b
    · subst b
      have small := ok a (mem_insert_self ..)
      unfold Prob.mass at small
      simp only [eq_self_iff_true, and_true]
      linarith [lightest c]
    · have zero : p.event (fun x => x = a ∧ d = b) = 0 := by simp [hd, Prob.event]
      linarith [h b c]

/-- Extract roughly uniform bins. -/
lemma extract (p : Prob A) (bad : A → Prop) {δ : ℝ} (pos : 0 ≤ δ)
    (small : ∀ a, ¬bad a → p.mass a * Nat.card B ≤ δ) :
    ∃ f : A → B, (p.map f).tv (unif B) ≤ δ + p.event bad := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  have n : 0 < (Nat.card B : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let s := univ.filter (fun a => ¬bad a)
  obtain ⟨f,h⟩ := greedy (B := B) p (div_nonneg pos n.le) s
    (fun a ha => (le_div_iff₀ n).mpr (small a ((mem_filter.mp ha).2)))
  -- Each good input contributes its mass to exactly one bin.
  have total : (∑ c, load p s f c) = 1 - p.event bad := by
    rw [← p.event_not bad]
    simp only [load, Prob.event_eq, ← Prob.avg_sum]
    apply p.avg_congr
    intro a
    by_cases h : bad a <;> simp [s, h]
  have dom b : load p s f b ≤ (p.map f).mass b := by
    rw [Prob.mass_map]
    exact p.event_mono fun _ ha => ha.2

  refine ⟨f, ?_⟩
  rw [Prob.tv_comm]
  have zero : (unif B).event (fun _ => False) = 0 := by simp [Prob.event]
  refine ((unif B).tv_le_bad _ (fun _ => False)
    (add_nonneg pos (p.event_nonneg bad)) (fun b _ => ?_)).trans (by rw [zero,add_zero])
  apply le_trans _ (dom b)
  have u := sum_le_sum (s := univ) (fun c _ => h c b)
  rw [total,sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    mul_add,mul_div_cancel₀ _ n.ne'] at u
  rw [mass_unif,← div_eq_mul_inv,div_le_iff₀ n]
  linarith
