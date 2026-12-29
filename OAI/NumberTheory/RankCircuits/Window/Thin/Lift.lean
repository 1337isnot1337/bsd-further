/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Thin.Spacing
public import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp

/-!
# Finite averages for a separated layout

Vary the right endpoint of each pair through consecutive shifts of one
window width. The change in a bounded function telescopes in each row.
-/

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Window

open Filter Finset
open scoped BigOperators

/-- Pair sum bound on separated layouts. -/
def SepBound (U D : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
    (∀ i, x i ∈ Set.Icc 0 U) → Separated x
      → (∑ p ∈ (univ : Finset (Fin (n+1))).offDiag, F |x p.1 - x p.2|) ≤ D * (n + 1)

namespace Thin

variable {n M : ℕ} [NeZero M] {B c : ℝ} {f g : ℝ → ℝ}

/-- Fix the left point. The distances to the right block increase by one
window width, so only the two endpoints contribute to the error. -/
private lemma row (bound : ∀ x, 0 ≤ x → |g x| ≤ B)
    (step : ∀ x, 0 ≤ x → f x = c + (g (x+width) - g x))
    (i j : Fin (n + 1)) (hij : i < j) (s : Fin M) :
    c - 2*B/M ≤ 𝔼 t : Fin M, f |point i s - point j t| := by
  let x := point j (0 : Fin M) - point i s
  have positive (t : Fin M) : 0 < point j t - point i s :=
    lt_trans (by norm_num : (0 : ℝ) < 100) (gap hij s t)
  have distance (t : Fin M) : |point i s - point j t| = x + t.val * width := by
    rw [abs_sub_comm, abs_of_pos (positive t)]
    unfold x
    rw [sub_add_eq_add_sub]
    simp [point]
  let h (k : ℕ) := g (x+k*width)
  have nonneg (t : ℕ) : 0 ≤ x + t * width :=
    add_nonneg (positive 0).le (mul_nonneg (Nat.cast_nonneg _) width_pos.le)
  have diff (t : ℕ) : f (x + t * width) = c + (h (t + 1) - h t) := by
    rw [step _ (nonneg t)]
    simp only [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have endpoints : -(2 * B) ≤ h M - h 0 := by
    have lo : -B ≤ h M := (abs_le.mp (bound _ (nonneg M))).1
    have hi : h 0 ≤ B := (abs_le.mp (bound _ (nonneg 0))).2
    linarith only [lo, hi]
  simp_rw [distance, diff]
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun t => h (t + 1) - h t),
    sum_range_sub, sub_eq_add_neg c, ← neg_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right endpoints (Nat.cast_nonneg _))

/-- Sample one point from each block. If every fixed point in an earlier
block scores at least `L` on average against each later block, the bound
on separated layouts gives `n * L ≤ D`. -/
theorem sample_grid {U D L : ℝ} (block : Fin (n + 1) → Fin M → ℝ)
    (inside : ∀ i t, block i t ∈ Set.Icc 0 U)
    (sep : ∀ t : Fin (n + 1) → Fin M, Separated (fun i => block i (t i)))
    (avg : ∀ i j, i < j → ∀ s, L ≤ 𝔼 t, f |block i s - block j t|)
    (h : SepBound U D f) : n * L ≤ D := by
  let p (t : Fin (n + 1) → Fin M) (i) := block i (t i)
  -- Average over the right endpoint with all other offsets fixed.
  have pair (i j) (hij : i < j) : L ≤ 𝔼 t, f |p t i - p t j| := by
    let e := (Equiv.funSplitAt j (Fin M)).symm
    let score t := f |p t i - p t j|
    change L ≤ 𝔼 t, score t
    rw [← Fintype.expect_equiv e (fun t => score (e t)) score (fun _ => rfl),
      ← univ_product_univ, expect_product, expect_comm]
    apply le_expect univ_nonempty
    intro y _
    simp only [score, p, e, Equiv.funSplitAt_symm_apply, hij.ne, ↓reduceDIte]
    exact avg i j hij (y ⟨i, hij.ne⟩)
  let pairs : Finset (Fin (n+1) × Fin (n+1)) := univ.offDiag
  have hc : (pairs.card : ℝ) = (n+1:ℝ)*n := by
    unfold pairs
    rw [offDiag_card, card_univ, Fintype.card_fin, ← Nat.mul_sub_one, Nat.add_sub_cancel]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have he : (𝔼 t, ∑ a ∈ pairs, f |p t a.1 - p t a.2|) ≤ D*(n+1) :=
    expect_le univ_nonempty fun t _ =>
      h n (p t) (fun i => inside i (t i)) (sep t)
  rw [expect_sum_comm] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n+1:ℝ))
  rw [← mul_assoc, ← hc, ← nsmul_eq_mul, ← sum_const, mul_comm _ D]
  refine le_trans (sum_le_sum fun a ha => ?_) he
  rcases lt_or_gt_of_ne (mem_offDiag.mp ha).2.2 with lt|gt
  · exact pair _ _ lt
  · simp_rw [abs_sub_comm (p _ a.1)]
    exact pair _ _ gt

end Thin

variable (S : Set Nat.Primes)

/-- Full score kernel. `z` is storage-squared, `c` rank correction,
`J` prime kernel. -/
def Thin.profile (X z c : ℝ) (J : ℝ → ℝ) (d : ℝ) : ℝ :=
  (z * Z S d + (c-X⁻¹)) + J d

def LargeBounds (θ : Nat.Primes → ℝ) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∀ᶠ X in atTop, ∃ z, |z| ≤ X^11 ∧
    SepBound (X^90) (X^24) (Thin.profile S X z (width^2*c) (K S θ))

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r a : ℕ}

/-- Use n+1 blocks and M offsets in each block. The layout cost per pair is
D/n. Averaging a first difference costs at most its two boundary terms. -/
theorem LargeBounds.rank_le (h : LargeBounds S θ r)
    (hz : Difference (Z S) 0) (hk : Difference (K S θ) (a*width^2)) : r ≤ a := by
  by_contra! lt
  obtain ⟨c,hc,hr⟩ := exists_between (show (a:ℝ) < r by exact_mod_cast lt)
  obtain ⟨u,A,hA,bu,du⟩ := hz
  obtain ⟨v,B,hB,bv,dv⟩ := hk
  let δ := width^2*(c-a)
  have hp : 0 < δ := mul_pos (pow_pos width_pos _) (sub_pos.mpr hc)
  obtain ⟨X,hx,hs,⟨z,hz,sep⟩⟩ := ((tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (10001:ℝ)).and ((eventually_gt_atTop ((2*(A+B)+2)/δ)).and
      (h c hr))))).exists
  have hn : (1:ℝ) ≤ X := by linarith
  have hX : 0 < X := by exact_mod_cast (zero_lt_one.trans_le hn)
  have : NeZero (X ^ 12) := ⟨(pow_pos hX _).ne'⟩
  let g (d : ℝ) := z * u d + v d
  have bg (d : ℝ) (hd : 0 ≤ d) : |g d| ≤ (X:ℝ)^11 * (A+B) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, mul_add]
    exact add_le_add (mul_le_mul hz (bu d hd) (abs_nonneg _) (by positivity))
      ((bv d hd).trans (le_mul_of_one_le_left hB (one_le_pow₀ hn)))
  have step (d : ℝ) (hd : 0 ≤ d) :
      Thin.profile S X z (width^2*c) (K S θ) d =
        (δ - (X:ℝ)⁻¹) + (g (d+width) - g d) := by
    unfold Thin.profile g δ
    linear_combination z * du d hd + dv d hd
  have inside (i : Fin (X ^ 25 + 1)) (t : Fin (X ^ 12)) :=
    Set.Icc_subset_Icc_right (Thin.range_fit hx) (Thin.within (pow_pos hX _) i t)
  have score := Thin.sample_grid Thin.point inside Thin.separated (Thin.row bg step) sep
  push_cast at score
  -- Divide the layout bound by X^24. The two boundary terms then cost 2 * (A+B).
  have cost : (X : ℝ) * δ - 1 - 2 * (A + B) ≤ 1 := by
    field_simp at score
    linarith only [score]
  linarith only [cost, (div_lt_iff₀ hp).mp hs]

end OAI.NumberTheory.RankCircuits.Window
