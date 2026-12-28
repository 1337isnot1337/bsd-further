/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Kernel
import Mathlib.Tactic.LinearCombination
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

For the quadratic label, subtracting its tangent at index `k` leaves
the square of the distance to `k`. For two distinct indices and positive
integer weights of total at most eight, the weighted remainder is positive
and smaller than the slope. It cannot be an integer multiple of the slope.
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
  intro eq
  unfold label at eq
  zify at eq hab
  let slope : ℤ := 9 * (n : ℤ) ^ 2 + 2 * k.val
  let error (u : Fin (n + 1)) := ((u.val : ℤ) - k.val) ^ 2
  have divides : slope ∣ a * error i + b * error j := by
    refine ⟨((a : ℤ) + b) * k.val - a * i.val - b * j.val, ?_⟩
    unfold slope error
    linear_combination eq
  have pos : 0 < a * error i + b * error j := by
    unfold error
    by_cases h : i = k
    · have h' : (j.val : ℤ) - k.val ≠ 0 := by omega
      positivity
    · have h' : (i.val : ℤ) - k.val ≠ 0 := by omega
      positivity
  have bound (u : Fin (n + 1)) : error u ≤ (n : ℤ) ^ 2 :=
    sq_le_sq' (by omega) (by omega)
  apply (Int.le_of_dvd pos divides).not_gt
  calc
    _ ≤ (a : ℤ) * n ^ 2 + (b : ℤ) * n ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (bound i) (by positivity))
        (mul_le_mul_of_nonneg_left (bound j) (by positivity))
    _ = ((a : ℤ) + b) * n ^ 2 := (add_mul ..).symm
    _ ≤ 8 * (n : ℤ) ^ 2 := mul_le_mul_of_nonneg_right hab (sq_nonneg _)
    _ < slope := by
      have hn : 0 < n := by omega
      unfold slope
      linarith [show 0 < (n : ℤ) ^ 2 by positivity]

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
