/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

variable {ι : Type*}

/-- Pair and three-point separation for a finite sample. -/
structure Separated (x : ι → ℝ) : Prop where
  spaced : ∀ i j, i ≠ j → 100 < |x i - x j|
  avoid
    : ∀ i j k,
      i ≠ j → ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 → 10 < |a * x i + b * x j - ((a:ℝ)+b) * x k|

/-!
# Separated blocks

Fix `n > 0` and positive integer weights `a, b` with `a + b ≤ 8`.
For indices in `0, ..., n`, the weighted sum of squares is below `9 * n^2`.
Dividing the weighted label sum by this base gives the weighted sum of
indices as quotient and the weighted sum of squares as remainder.
Together they determine the scaled variance `a * b * (i - j)^2`,
which vanishes exactly when the indices coincide.
-/

namespace Thin

variable {n M : ℕ}

def label (i : Fin (n+1)) : ℕ := 9 * n^2 * i.val + i.val^2

lemma label_lt {i j : Fin (n+1)} (h : i < j) : label i < label j := by
  have ij : i.val < j.val := h
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ ij.le)
    (Nat.pow_lt_pow_left ij (by decide))

private lemma convex {i j : Fin (n+1)} (k : Fin (n+1)) (hij : i ≠ j)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 8) :
    a * label i + b * label j ≠ (a+b) * label k := by
  have hn : 0 < n := by omega
  let base := 9 * n ^ 2
  let variance (s : ℕ) : ℤ :=
    ((a : ℤ) + b) * (s % base : ℕ) - ((s / base : ℕ) : ℤ) ^ 2
  have variance_eq (u v : Fin (n + 1)) :
      variance (a * label u + b * label v) = (a : ℤ) * b * ((u.val : ℤ) - v.val) ^ 2 := by
    have low : a * u.val ^ 2 + b * v.val ^ 2 < base := by
      calc
        _ ≤ a * n ^ 2 + b * n ^ 2 := by
          gcongr
          · exact u.is_le
          · exact v.is_le
        _ = (a + b) * n ^ 2 := (add_mul ..).symm
        _ < 9 * n ^ 2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hab) (pow_pos hn _)
    have split : a * u.val ^ 2 + b * v.val ^ 2 + base * (a * u.val + b * v.val) =
        a * label u + b * label v := by
      unfold label base
      ring
    obtain ⟨q, r⟩ := (Nat.div_mod_unique (Nat.zero_lt_of_lt low)).mpr ⟨split, low⟩
    unfold variance
    rw [q, r]
    push_cast
    ring
  intro eq
  have hdiff : (i.val : ℤ) - j.val ≠ 0 := by omega
  have pos : 0 < variance (a * label i + b * label j) := by
    rw [variance_eq]
    positivity
  rw [eq, add_mul, variance_eq, sub_self] at pos
  simp at pos

def point (i : Fin (n+1)) (t : Fin M) : ℝ :=
  1000 * M * (label i : ℝ) + (t.val : ℝ) * width

private lemma margin (t : Fin M) : (t.val : ℝ) * width ≤ M := by
  exact (mul_le_of_le_one_right (by positivity) (width_lt_half.trans (by norm_num)).le).trans
    (by exact_mod_cast t.isLt.le)

/-- Moving to a larger weighted label gains at least 1000M. The offsets
on the smaller side cost at most 8M, and those on the larger side only help. -/
private lemma weighted_gap {i j k l : Fin (n + 1)} {a b : ℕ} (hab : a + b ≤ 8)
    (h : a * label i + b * label j < a * label k + b * label l)
    (s t u v : Fin M) :
    100 < a * point k u + b * point l v - (a * point i s + b * point j t) := by
  have one : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from Nat.zero_lt_of_lt s.isLt)
  have le : (a : ℝ) * label i + b * label j + 1 ≤ a * label k + b * label l := by
    exact_mod_cast h
  have h₈ : (a : ℝ) + b ≤ 8 := by exact_mod_cast hab
  have pos (w : Fin M) := mul_nonneg (Nat.cast_nonneg (α := ℝ) w.val) width_pos.le
  unfold point
  linarith only [one, mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_right h₈ (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_left (margin s) (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left (margin t) (Nat.cast_nonneg (α := ℝ) b),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (pos u),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (pos v)]

lemma gap {i j : Fin (n + 1)} (h : i < j) (s t : Fin M) : 100 < point j t - point i s := by
  simpa using weighted_gap (i := i) (j := i) (k := j) (l := j) (a := 1) (b := 0)
    (by decide) (by simpa using label_lt h) s s t t

lemma separated (t : Fin (n+1) → Fin M) : Separated (fun i => point i (t i)) := by
  refine ⟨fun i j hij => ?_, fun i j k hij a b ha hb hab => ?_⟩
  · rcases lt_or_gt_of_ne hij with h | h
    · rw [abs_sub_comm]
      exact (gap h _ _).trans_le (le_abs_self _)
    · exact (gap h _ _).trans_le (le_abs_self _)
  · have different := convex k hij ha hb hab
    rw [add_mul] at different ⊢
    apply lt_trans (show (10 : ℝ) < 100 by norm_num)
    rcases lt_or_gt_of_ne different with h | h
    · rw [abs_sub_comm]
      exact (weighted_gap hab h (t i) (t j) (t k) (t k)).trans_le (le_abs_self _)
    · exact (weighted_gap hab h (t k) (t k) (t i) (t j)).trans_le (le_abs_self _)

lemma within (hn : 0 < n) (i : Fin (n+1)) (t : Fin M) :
    point i t ∈ Set.Icc 0 (10001 * (M:ℝ) * (n:ℝ)^3) := by
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have w := width_pos
  have bound : (label i : ℝ) ≤ 10 * n^3 := by
    simp only [label, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ 9 * (n:ℝ)^2 * n + (n:ℝ)^2 := by gcongr
      _ ≤ 10 * (n:ℝ)^3 := by linarith [pow_le_pow_right₀ one (show 2 ≤ 3 by decide)]
  unfold point
  refine ⟨by positivity, ?_⟩
  have hm := margin t
  linarith only [hm, mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) M),
    mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) one) (Nat.cast_nonneg (α := ℝ) M)]

lemma range_fit {X : ℕ} (hx : 10001 ≤ (X : ℝ)) :
    10001 * ((X^12 : ℕ) : ℝ) * ((X^25 : ℕ) : ℝ)^3 ≤ (X:ℝ)^90 := by
  push_cast
  have h : (10001:ℝ) ≤ (X:ℝ)^3 :=
    hx.trans (le_self_pow₀ (by linarith : (1:ℝ) ≤ X) (by decide))
  calc
    _ ≤ (X:ℝ)^3 * X^12 * (X^25)^3 := by gcongr
    _ = _ := by ring

end Thin
end OAI.NumberTheory.RankCircuits.Window
