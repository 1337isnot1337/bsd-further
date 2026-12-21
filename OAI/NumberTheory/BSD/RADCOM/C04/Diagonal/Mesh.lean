/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Mesh induction and triangle areas
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
open Set

variable {a b : ℝ}

/-- Induct through the interval `[a,b]`, using steps of size at most ε. -/
theorem march
    {ε : ℝ} (he : 0 < ε)
    (hab : a ≤ b)
    (P : ℝ → Prop) (ha : P a) (step : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y - x ≤ ε → P x → P y)
    : P b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  rw [div_lt_iff₀ he] at hn
  suffices h : ∀ n : ℕ, ∀ y, a ≤ y → y ≤ b → y - a ≤ n * ε → P y from h n b hab le_rfl hn.le
  intro n
  induction n with
  | zero =>
    intro y hay _ h
    rw [Nat.cast_zero, zero_mul, sub_nonpos] at h
    exact (h.antisymm hay).symm ▸ ha
  | succ n ih =>
    intro y hay hyb h
    rw [Nat.cast_succ, add_mul, one_mul] at h
    by_cases h' : y - a ≤ ε
    · exact step a y le_rfl hay hyb h' ha
    push Not at h'
    have hx : a ≤ y - ε := by linarith
    have hxy := sub_le_self y he.le
    exact step _ _ hx hxy hyb (by linarith) (ih _ hx (hxy.trans hyb) (by linarith))

theorem le_of_mult_eps {x y : ℝ} (C : ℝ) (h : ∀ ε : ℝ, 0 < ε → x ≤ y + C * ε) : x ≤ y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨d, hd, small⟩ := exists_pos_mul_lt hε C
  exact (h d hd).trans (add_le_add le_rfl small.le)

/-- An upper bound quadratic in the step size allows no net increase. -/
theorem end_le_start {g : ℝ → ℝ} (hab : a ≤ b) (R : ℝ)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → g y - g x ≤ R * (y - x) ^ 2) :
    g b ≤ g a := by
  rcases le_total R 0 with hR | hR
  · exact sub_nonpos.mp ((h a b le_rfl hab le_rfl).trans
      (mul_nonpos_of_nonpos_of_nonneg hR (sq_nonneg _)))
  apply le_of_mult_eps (R * (b - a))
  intro ε he
  apply march he hab (fun x => g x ≤ g a + R * (x - a) * ε) (by simp)
  intro x y hax hxy hyb hstep hx
  have h' := mul_le_mul_of_nonneg_left hstep (mul_nonneg hR (sub_nonneg.mpr hxy))
  linear_combination hx + h x y hax hxy hyb + h'

/-- Subtract the area under the affine profile. The right endpoint rule
leaves a quadratic error on each subinterval. -/
theorem triangle_lower (g : ℝ → ℝ) (hab : a ≤ b) (R t : ℝ)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → R * ((y - x) * (t - y)) ≤ g y - g x) :
    R * (((t - a) ^ 2 - (t - b) ^ 2) / 2) ≤ g b - g a := by
  have he := end_le_start (g := fun x => -(R * (t - x) ^ 2 / 2) - g x) hab (R / 2) (by
    intro x y hax hxy hyb
    linear_combination h x y hax hxy hyb)
  linear_combination he

/-- Reverse the interval to convert a left endpoint upper bound into
a right endpoint lower bound. -/
theorem triangle_left (g : ℝ → ℝ) (hab : a ≤ b) (R t : ℝ)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → g y - g x ≤ R * ((y - x) * (t - x))) :
    g b - g a ≤ R * (((t - a) ^ 2 - (t - b) ^ 2) / 2) := by
  have back := triangle_lower (fun x => g (-x)) (neg_le_neg hab) R (-t) (by
    intro x y hx hxy hy
    linear_combination h (-y) (-x) (le_neg.mp hy) (neg_le_neg hxy) (neg_le.mp hx))
  simp only [neg_neg] at back
  linear_combination back

/-- The positive part agrees with the affine profile up to the cutoff.
Past the cutoff the hypothesis already forbids any further increase. -/
theorem triangle_upper (g : ℝ → ℝ) (hab : a ≤ b) (R t : ℝ)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → g y - g x ≤ R * ((y - x) * max (t - x) 0)) :
    g b - g a ≤ R * (((max (t - a) 0) ^ 2 - (max (t - b) 0) ^ 2) / 2) := by
  rcases le_total t a with hta | hat
  · simpa [max_eq_right (sub_nonpos.mpr hta), max_eq_right (sub_nonpos.mpr (hta.trans hab))]
      using h a b le_rfl hab le_rfl
  have left := triangle_left g (le_min hab hat) R t (by
    intro x y hx hxy hy
    have hxt := hxy.trans (hy.trans (min_le_right ..))
    simpa only [max_eq_left (sub_nonneg.mpr hxt)] using h x y hx hxy (hy.trans (min_le_left ..)))
  rw [max_eq_left (sub_nonneg.mpr hat)]
  rcases le_total b t with hbt | htb
  · rw [max_eq_left (sub_nonneg.mpr hbt)]
    rwa [min_eq_left hbt] at left
  have right : g b - g t ≤ 0 := by simpa using h t b hat htb le_rfl
  rw [min_eq_right htb] at left
  rw [max_eq_right (sub_nonpos.mpr htb)]
  linear_combination left + right

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
