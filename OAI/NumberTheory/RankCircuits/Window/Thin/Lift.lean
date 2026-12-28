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

private lemma interval (bound : ∀ x, 0 ≤ x → |g x| ≤ B)
    (step : ∀ x, 0 ≤ x → f x = c + (g (x+width) - g x)) (x : ℝ) (hx : 0 ≤ x) :
    c - 2*B/M ≤ 𝔼 t : Fin M, f (x+t.val*width) := by
  let h (k : ℕ) := g (x+k*width)
  have nonneg (t : ℕ) : 0 ≤ x + t * width :=
    add_nonneg hx (mul_nonneg (Nat.cast_nonneg _) width_pos.le)
  have diff (t : ℕ) : f (x + t * width) = c + (h (t + 1) - h t) := by
    rw [step _ (nonneg t)]
    simp only [h, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have endpoints : -(2 * B) ≤ h M - h 0 := by
    have lo : -B ≤ h M := (abs_le.mp (bound _ (nonneg M))).1
    have hi : h 0 ≤ B := (abs_le.mp (bound _ (nonneg 0))).2
    linarith only [lo, hi]
  simp_rw [diff]
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun t => h (t + 1) - h t),
    sum_range_sub, sub_eq_add_neg c, ← neg_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right endpoints (Nat.cast_nonneg _))

/-- Average over one coordinate with all other coordinates fixed. -/
private lemma one_coord {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (F : (ι → Fin M) → ℝ) {b : ℝ}
    (h : ∀ y : {j // j ≠ i} → Fin M,
      b ≤ 𝔼 t : Fin M, F ((Equiv.funSplitAt i (Fin M)).symm (t,y))) :
    b ≤ 𝔼 t, F t := by
  let e := (Equiv.funSplitAt i (Fin M)).symm
  rw [← Fintype.expect_equiv e (fun p => F (e p)) F (fun _ => rfl),
    ← univ_product_univ, expect_product, expect_comm]
  exact le_expect univ_nonempty fun y _ => h y

theorem sample_grid (x : Fin (n+1) → ℝ) (U D : ℝ)
    (ok : ∀ t : Fin (n+1) → Fin M, (∀ i, x i + (t i).val * width ∈ Set.Icc 0 U) ∧
      Separated (fun i => x i + (t i).val * width))
    (gap : ∀ i j, i < j → ∀ s : Fin M, 0 ≤ x j - (x i + s.val*width))
    (bound : ∀ y, 0 ≤ y → |g y| ≤ B)
    (step : ∀ y, 0 ≤ y → f y = c + (g (y+width) - g y))
    (h : SepBound U D f) : n * (c - 2*B/M) ≤ D := by
  let p (t : Fin (n+1) → Fin M) (i) := x i + (t i).val * width
  have row (i j) (hij : i < j) :
      c - 2*B/M ≤ 𝔼 t, f |p t i - p t j| := by
    apply one_coord j
    intro y
    let s := y ⟨i,hij.ne⟩
    have lo := gap i j hij s
    refine (interval (M := M) bound step _ lo).trans_eq ?_
    refine expect_congr rfl fun t _ => ?_
    have hn := add_nonneg lo (mul_nonneg (Nat.cast_nonneg (α := ℝ) t.val) width_pos.le)
    simp only [p, Equiv.funSplitAt_symm_apply, hij.ne, ↓reduceDIte, s]
    rw [abs_sub_comm, ← sub_add_eq_add_sub, abs_of_nonneg hn]
  let pairs : Finset (Fin (n+1) × Fin (n+1)) := univ.offDiag
  have hc : (pairs.card : ℝ) = (n+1:ℝ)*n := by
    unfold pairs
    rw [offDiag_card, card_univ, Fintype.card_fin, ← Nat.mul_sub_one, Nat.add_sub_cancel]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have he : (𝔼 t, ∑ a ∈ pairs, f |p t a.1 - p t a.2|) ≤ D*(n+1) :=
    expect_le univ_nonempty fun t _ => h n _ (ok t).1 (ok t).2
  rw [expect_sum_comm] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n+1:ℝ))
  rw [← mul_assoc, ← hc, ← nsmul_eq_mul, ← sum_const, mul_comm _ D]
  refine le_trans (sum_le_sum fun a ha => ?_) he
  rcases lt_or_gt_of_ne (mem_offDiag.mp ha).2.2 with lt|gt
  · exact row _ _ lt
  · simp_rw [abs_sub_comm (p _ a.1)]
    exact row _ _ gt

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
  let n := X^25
  let M := X^12
  have : NeZero M := ⟨(pow_pos hX _).ne'⟩
  let w (i : Fin (n+1)) : ℝ := 1000 * M * (Thin.label i : ℝ)
  have ok (t : Fin (n+1) → Fin M) :
      (∀ i, w i + (t i).val * width ∈ Set.Icc 0 ((X:ℝ)^90)) ∧
      Separated (fun i => w i + (t i).val * width) :=
    ⟨fun i => Set.Icc_subset_Icc_right (Thin.range_fit hx)
      (Thin.within (pow_pos hX _) i (t i)), Thin.separated t⟩
  have gap (i j) (hij : i < j) (s : Fin M) : 0 ≤ w j - (w i + s.val*width) := by
    have h' := Thin.gap hij s (0 : Fin M)
    simpa [Thin.point,w] using (show (0:ℝ) ≤ 100 by norm_num).trans h'.le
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
  have score := Thin.sample_grid w _ _ ok gap bg step sep
  dsimp only [n,M] at score
  push_cast at score
  -- Divide the layout bound by X^24. The two boundary terms then cost 2 * (A+B).
  have cost : (X : ℝ) * δ - 1 - 2 * (A + B) ≤ 1 := by
    field_simp at score
    linarith only [score]
  linarith only [cost, (div_lt_iff₀ hp).mp hs]

end OAI.NumberTheory.RankCircuits.Window
