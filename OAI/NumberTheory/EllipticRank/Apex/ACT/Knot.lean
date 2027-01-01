/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Cert
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

/-- Subdivision center, total width `w`. -/
def knot (w : ℝ) {n : ℕ} (i : Fin n) : ℝ :=
  (i.val + 1/2 : ℝ) * (w/n) - w/2

variable {w : ℝ} (hw : 0 < w) {n : ℕ}

include hw

theorem abs_knot_add (i : Fin n) :
    |knot w i| + w/n/2 ≤ w/2 := by
  cash [i.isLt] unfold [knot]

omit hw

theorem knot_separate {i j : Fin n} (h : i ≠ j) :
    w/n ≤ |knot w i - knot w j| := by
  have : i.val ≠ j.val := fun e => h (Fin.ext e)
  cash unfold [knot]

theorem knot_unique {i j : Fin n} {x : ℝ} (hi : |x - knot w i| < w/n/2)
    (hj : |x - knot w j| ≤ w/n/2) : i = j := by
  by_contra h
  cash [knot_separate (w := w) h]

include hw in
theorem knot_cover (hn : 0 < n) {x : ℝ} (hx : |x| ≤ w/2) :
    ∃ i : Fin n, |x - knot w i| ≤ w/n/2 := by
  let i := min ⌊(x+w/2)/(w/n)⌋₊ (n-1)
  have : i < n := lt_of_le_of_lt (min_le_right ..) (by omega)
  refine ⟨⟨i,this⟩, ?_⟩
  unfold knot
  change |x - ((i + 1/2 : ℝ)*_ - w/2)| ≤ _
  cash unfold [i]

/-- Tangent line to square function at `a`, evaluated at `x`. -/
def tangent (a x : ℝ) := 2*a*x - a^2

/-- Each midpoint threshold gives the increment between consecutive tangents. -/
theorem grid_tone (a h x : ℝ) (i : Fin n) :
    2 * h * (∑ t : Fin n, if t < i then x - (a + t.val * h + h / 2) else 0) =
      tangent (a + i.val * h) x - tangent a x := by
  let F (k : ℕ) := tangent (a + k * h) x
  have step (k : ℕ) : 2 * h * (x - (a + k * h + h / 2)) = F (k + 1) - F k := by
    unfold F tangent
    rw [Nat.cast_add, Nat.cast_one]
    ring
  calc
    _ = 2 * h * ∑ k ∈ Finset.range n,
        if k ∈ Finset.range i.val then x - (a + k * h + h / 2) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [Finset.mem_range, Fin.lt_def]
    _ = ∑ k ∈ Finset.range i.val, (F (k + 1) - F k) := by
      rw [Finset.sum_ite_mem, Finset.range_inter_range, min_eq_right i.isLt.le,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => step k
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp [F]

/-- In units of the step, the tangent advantage is quadratic in the index
distance. The worst displacement is toward the competing center. -/
theorem grid_margin {a h x δ : ℝ} (hh : 0 < h) (i j : Fin n)
    (hx : |x - (a + i.val * h)| ≤ h / 2 - δ) :
    let d := |(i.val : ℝ) - j.val|
    2 * h * (d * (δ + (d - 1) * h / 2)) ≤
      tangent (a + i.val * h) x - tangent (a + j.val * h) x := by
  let k := (i.val : ℝ) - j.val
  have error : |k * (x - (a + i.val * h))| ≤ |k| * (h / 2 - δ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg k)
  calc
    _ = 2 * h * (|k| ^ 2 * h / 2 + -(|k| * (h / 2 - δ))) := by
      dsimp [k]
      ring
    _ ≤ 2 * h * (|k| ^ 2 * h / 2 + k * (x - (a + i.val * h))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add le_rfl (abs_le.mp error).1
    _ = _ := by
      rw [sq_abs]
      unfold k tangent
      ring

/-- Distinct indices are at least one step apart, so the sharp bound
includes the entire local slack. -/
theorem le_grid_margin {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    {i j : Fin n} (ne : i ≠ j) :
    let d := |(i.val : ℝ) - j.val|
    δ ≤ d * (δ + (d - 1) * h / 2) := by
  have hd : 1 ≤ |(i.val : ℝ) - j.val| := by
    have : i.val ≠ j.val := fun e => ne (Fin.ext e)
    cash
  have extra := div_nonneg (mul_nonneg (sub_nonneg.mpr hd) hh.le) (by norm_num : (0 : ℝ) ≤ 2)
  exact (le_mul_of_one_le_left hδ hd).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right extra) (abs_nonneg _))

theorem knot_eq_grid (w : ℝ) (i : Fin n) :
    knot w i = (w / n / 2 - w / 2) + i.val * (w / n) := by
  unfold knot
  ring

theorem tangent_lt {x a b : ℝ} (h : 2*|x-a| < |a-b|) :
    tangent b x < tangent a x := by
  have : |x-a| < |x-b| := by cash
  unfold tangent
  nlinarith only [sq_lt_sq.mpr this]

theorem tangent_knot {i : Fin n} {x : ℝ} (h : |x-knot w i| < w/n/2)
    (j : Fin n) : tangent (knot w j) x ≤ tangent (knot w i) x ∧
      (tangent (knot w j) x = tangent (knot w i) x → i = j) := by
  by_cases e : i = j
  · simp [e]
  · let δ := w / n / 2 - |x - knot w i|
    have slack : 0 < δ := sub_pos.mpr h
    have step : 0 < w / n := by linarith only [h, abs_nonneg (x - knot w i)]
    have hx : |x - knot w i| ≤ w / n / 2 - δ := by
      simp [δ]
    rw [knot_eq_grid] at hx
    have bound := grid_margin step i j hx
    rw [← knot_eq_grid, ← knot_eq_grid] at bound
    have strict : tangent (knot w j) x < tangent (knot w i) x := by
      apply sub_pos.mp
      exact lt_of_lt_of_le (mul_pos (by positivity : 0 < 2 * (w / n))
        (slack.trans_le (le_grid_margin step slack.le e))) bound
    exact ⟨strict.le, fun eq => (strict.ne eq).elim⟩

end OAI.NumberTheory.EllipticRank.Apex
