/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

/-- A bounded function cannot double its excess over a fixed level at every point. -/
theorem le_of_double {X : Type*} {P : X → Prop} {f : X → ℝ} {B k : ℝ}
    (bd : ∀ x, P x → f x ≤ B)
    (step : ∀ x, P x → ∃ y, P y ∧ 2 * f x ≤ f y + k) {x} (hx : P x) : f x ≤ k := by
  let m := sSup (f '' {u | P u})
  have ub {u} (hu : P u) : f u ≤ m :=
    le_csSup ⟨B, by rintro _ ⟨v, hv, rfl⟩; exact bd _ hv⟩ ⟨u, hu, rfl⟩
  have h : m ≤ (m + k) / 2 := by
    refine csSup_le ⟨_, x, hx, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, h⟩ := step u hu
    linarith only [h, ub hv]
  linarith only [ub hx, h]

/-- Bounded midpoint convexity implies the secant inequality, including coincident endpoints. -/
theorem secant_of_midpoint {f : ℝ → ℝ} {x y z B : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (bd : ∀ u, x ≤ u → u ≤ z → f u ≤ B)
    (mid : ∀ t u, 0 ≤ t → x ≤ u → t + (t + u) ≤ z → 2 * f (t + u) ≤ f u + f (t + (t + u))) :
    (z - x) * (f y - f x) ≤ (y - x) * (f z - f x) := by
  let g r := (z - x) * (f r - f x) - (r - x) * (f z - f x)
  have hxz := sub_nonneg.mpr (hxy.trans hyz)
  have gm t u (ht : 0 ≤ t) (hu : x ≤ u) (hle : t + (t + u) ≤ z) :
      2 * g (t + u) ≤ g u + g (t + (t + u)) := by
    dsimp [g]
    linear_combination (z - x) * mid t u ht hu hle
  have gx : g x = 0 := by simp [g]
  have gz : g z = 0 := by simp [g]
  apply sub_nonpos.mp
  refine le_of_double (P := (· ∈ Icc x z)) (f := g)
    (B := (z - x) * (B - f x) + (z - x) * |f z - f x|) ?_ ?_ ⟨hxy, hyz⟩
  · rintro u ⟨l, r⟩
    unfold g
    rw [sub_eq_add_neg (_ * _), ← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right (bd u l r) _) hxz)
      ((mul_le_mul_of_nonneg_left (neg_le_abs _) (sub_nonneg.mpr l)).trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_right r _) (abs_nonneg _)))
  rintro u ⟨l, r⟩
  rcases le_total (u - x) (z - u) with h | h
  · have m := gm (u - x) x (sub_nonneg.mpr l) le_rfl (by linarith)
    rw [sub_add_cancel, gx] at m
    exact ⟨u - x + u, ⟨by linarith, by linarith⟩, m.trans_eq (add_comm ..)⟩
  · have m := gm (z - u) (u - (z - u)) (sub_nonneg.mpr r) (by linarith) (by linarith)
    rw [add_sub_cancel, sub_add_cancel, gz] at m
    exact ⟨u - (z - u), ⟨by linarith, by linarith⟩, m⟩

end OAI.NumberTheory.BSD.RADCOM
