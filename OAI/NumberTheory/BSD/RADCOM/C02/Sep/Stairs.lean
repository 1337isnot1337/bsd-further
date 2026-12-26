/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Board
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A finite staircase with a strict exponential price gap. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open Filter Real Finset

namespace Stair

def r (L : ℝ) := √L
def j (L : ℝ) := L ^ 10
def W (L : ℝ) := j L + 1
def t (L : ℝ) (i : ℕ) := 4 * ((i : ℝ) + 1) * r L
def s (L : ℝ) (i : ℕ) := t L i + r L
def a (L : ℝ) := exp (4 * r L / j L) - 1
def b (L : ℝ) (i : ℕ) := exp ((if i = 0 then 5 * r L else 4 * r L) / j L) - 1
def U (L : ℝ) (i : ℕ) :=
  (if i = 0 then 0.22 * r L + L ^ (1 / 4 : ℝ) else boardTail (r L) (s L (i - 1))) +
    boardTail (r L) (t L i) + 10 * L / j L
def V (L : ℝ) (i : ℕ) :=
  boardTail (r L) (s L i) + boardTail (r L) (t L i) + 10 * L / j L
def P (L : ℝ) (n : ℕ) := boardTail (r L) (s L (n - 1)) + boardTail (r L) (t L (n - 1))
def Q (L : ℝ) := 2 * L * (√(j L ^ 2 + 1) - j L)

private lemma exp_small {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.0001) :
    exp x ≤ 1 + 1.001 * x := by
  refine (exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
  nlinarith

private lemma exp_neg_bound {c : ℝ} {n : ℕ} (h : 1 ≤ c * 2.71 ^ n) :
    exp (-(n : ℝ)) ≤ c := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), ← mul_one (n : ℝ), exp_nat_mul]
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ c * 2.71 ^ n) (by positivity)
  exact h.trans (by gcongr; linarith [exp_one_gt_d9])

private lemma tail_step {R : ℝ} (hR : 10000 ≤ R) (u : ℝ) :
    boardTail R (u + 4 * R) ≤ 0.001 * boardTail R u := by
  have hp : 0 < R / 2 + 1 := by linarith
  have he : exp (-(7 : ℝ)) ≤ 0.001 := by
    exact_mod_cast exp_neg_bound (n := 7) (c := 0.001) (by norm_num)
  unfold boardTail
  rw [show (2 * R - (u + 4 * R)) / (R / 2 + 1) =
    -4 * R / (R / 2 + 1) + (2 * R - u) / (R / 2 + 1) by ring, exp_add, mul_left_comm]
  gcongr
  exact le_trans (exp_le_exp.mpr ((div_le_iff₀ hp).mpr (by linarith))) he

private lemma tail_sum {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hd : ∀ i, f (i + 1) ≤ 0.001 * f i) (n : ℕ) :
    ∑ i ∈ range n, f i ≤ 1.002 * f 0 := by
  have h := sum_le_sum (s := range n) (fun i _ => hd i)
  rw [← mul_sum, ← add_le_add_iff_right (f 0), ← sum_range_succ', sum_range_succ] at h
  linarith [hf n, hf 0]

variable {L : ℝ}

private lemma tail_bounds (hR : 10000 ≤ r L) :
    boardTail (r L) (t L 0) ≤ 0.0096 * r L ∧
    boardTail (r L) (s L 0) ≤ 0.0014 * r L := by
  have hp : 0 < r L / 2 + 1 := by linarith
  have he : exp (0.01) ≤ 1.011 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have he4 : exp (-(4 : ℝ)) ≤ 0.0186 := by
    exact_mod_cast exp_neg_bound (n := 4) (c := 0.0186) (by norm_num)
  have he6 : exp (-(6 : ℝ)) ≤ 0.0026 := by
    exact_mod_cast exp_neg_bound (n := 6) (c := 0.0026) (by norm_num)
  unfold boardTail s t
  norm_num
  constructor
  · have hh := mul_le_mul he4 he (exp_pos _).le (by norm_num)
    rw [← exp_add] at hh
    exact (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr
      ((div_le_iff₀ hp).mpr (by linarith))).trans hh) hp.le).trans (by linarith)
  · have hh := mul_le_mul he6 he (exp_pos _).le (by norm_num)
    rw [← exp_add] at hh
    exact (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr
      ((div_le_iff₀ hp).mpr (by linarith))).trans hh) hp.le).trans (by linarith)

private lemma tails {p : ℕ} (hR : 10000 ≤ r L) (hp : L ^ (1 / 4 : ℝ) ≤ p)
    (hp' : (p : ℝ) + 1 ≤ 0.0001 * r L) (hj : 0 < j L)
    (hj1 : 1 ≤ j L) (hlog : log (j L) + 4 ≤ p) (herr : 10 * L / j L ≤ 1) :
    P L (p + 1) ≤ r L / j L ∧
    ∑ i ∈ range (p + 1), U L i ≤ 0.2315 * r L ∧
    ∑ i ∈ range (p + 1), V L i ≤ 0.0112 * r L := by
  obtain ⟨ht, hs⟩ := tail_bounds hR
  have ht' := tail_sum (f := fun i => boardTail (r L) (t L i))
    (fun i => by unfold boardTail r; positivity)
    (fun i => by rw [show t L (i + 1) = t L i + 4 * r L by unfold t; push_cast; ring]
                 exact tail_step hR _) (p + 1)
  have hs' := tail_sum (f := fun i => boardTail (r L) (s L i))
    (fun i => by unfold boardTail r; positivity)
    (fun i => by rw [show s L (i + 1) = s L i + 4 * r L by unfold s t; push_cast; ring]
                 exact tail_step hR _)
  have hc : ((p : ℝ) + 1) * (10 * L / j L) ≤ 0.0001 * r L :=
    (mul_le_of_le_one_right (by positivity) herr).trans hp'
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ u, t L p - 4 * r L ≤ u → boardTail (r L) u ≤ (r L / 2 + 1) / j L := by
      intro u hu
      unfold boardTail
      rw [div_eq_mul_inv _ (j L), ← exp_log hj, ← exp_neg]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [exp_le_exp, div_le_iff₀ (by linarith : 0 < r L / 2 + 1)]
      unfold t at hu
      have : 0 ≤ log (j L) := log_nonneg hj1
      nlinarith
    -- Absorb the two prefactors with the unused exponential decay.
    unfold P
    simp only [Nat.add_sub_cancel]
    have h' : ∀ u, t L p ≤ u → boardTail (r L) u ≤ r L / j L / 2 := by
      intro u hu
      have hh := h (u - 4 * r L) (by linarith)
      have hd := tail_step hR (u - 4 * r L)
      rw [sub_add_cancel] at hd
      exact hd.trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans
        (by field_simp; linarith))
    linarith [h' (s L p) (by unfold s; linarith), h' (t L p) le_rfl]
  · unfold U
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linarith [hs' p]
  · unfold V
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    push_cast
    linarith [hs' (p + 1)]

/-- Write each exponential as its mass times a small correction. The log cost
is bounded uniformly because every nonzero mass is at least 1/J. -/
private lemma weighted {D R J : ℝ} (hR : 10000 ≤ R) (hJ : 100000 * R ≤ J)
    (hl : log J ≤ R) (hD : 4 ≤ D) (hD' : D ≤ 5) {w : ℝ}
    (hw : w = exp (D * R / J) - 1) :
    0 < w ∧ w ≤ 6 * (R / J) ∧ ∀ u, 0 ≤ u → u ≤ R →
      exp ((u + J * log w) / (J + 1)) ≤
        w + (D + 0.02) * (R / J) * (u + log J) / (J + 1) := by
  have hj : 0 < J := by linarith
  have hr : 0 < R := by linarith
  have hd : 0 < D := by linarith
  have hx : D * R / J ≤ 0.0001 := by rw [div_le_iff₀ hj]; nlinarith
  have hw' : 1 / J ≤ w := by
    rw [hw]
    have h : 1 / J ≤ D * R / J := by gcongr; nlinarith
    linarith [add_one_le_exp (D * R / J)]
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw'
  have hw1 : w ≤ 1.001 * D * (R / J) := by
    rw [hw, show 1.001 * D * (R / J) = 1.001 * (D * R / J) by ring]
    linarith [exp_small (by positivity) hx]
  have hw2 := show w ≤ 6 * (R / J) by
    exact hw1.trans (by gcongr; linarith)
  refine ⟨hw0, hw2, fun u hu hu' => ?_⟩
  have hl' : -log w ≤ log J := by
    have h := log_le_log (by positivity) hw'
    rw [log_div (by norm_num) hj.ne', log_one] at h
    linarith
  have hx' : (u + log J) / (J + 1) ≤ 0.0001 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hh : 0 ≤ u + log J := add_nonneg hu (log_nonneg (by linarith))
  rw [show (u + J * log w) / (J + 1) = log w + (u - log w) / (J + 1) by field_simp; ring,
    exp_add, exp_log hw0]
  have h := (exp_le_exp.mpr (div_le_div_of_nonneg_right
    (show u - log w ≤ u + log J by linarith) (by positivity : 0 ≤ J + 1))).trans
      (exp_small (by positivity) hx')
  refine (mul_le_mul_of_nonneg_left h hw0.le).trans ?_
  rw [mul_add, mul_one, add_le_add_iff_left,
    show w * (1.001 * ((u + log J) / (J + 1))) = (w * 1.001) * (u + log J) / (J + 1) by ring]
  have : w * 1.001 ≤ (D + 0.02) * (R / J) := by
    refine (mul_le_mul_of_nonneg_right hw1 (by norm_num : (0 : ℝ) ≤ 1.001)).trans ?_
    rw [mul_right_comm]
    gcongr
    linarith
  gcongr

/-- Sum the corrections with the distinct mass bounds 4.02 and 5.02.
The resulting coefficient is at most 4.02·0.2316 + 5.02·0.0113 < 0.99. -/
private lemma cost {n : ℕ} (hL : 0 < L) (hR : 10000 ≤ r L) (hJ : 100000 * r L ≤ j L)
    (hl : log (j L) ≤ r L) (hl' : (n : ℝ) * log (j L) ≤ 0.0001 * r L)
    (hu : ∑ i ∈ range n, U L i ≤ 0.2315 * r L)
    (hv : ∑ i ∈ range n, V L i ≤ 0.0112 * r L) :
    0 ≤ ∑ i ∈ range n, (a L + b L i) ∧
    ∑ i ∈ range n, (a L + b L i) ≤ (n : ℝ) * (12 * (r L / j L)) ∧
    ∑ i ∈ range n, (exp ((U L i + j L * log (a L)) / W L) +
      exp ((V L i + j L * log (b L i)) / W L)) ≤
      ∑ i ∈ range n, (a L + b L i) + 0.99 * r L * (r L / j L) / W L := by
  have ha := weighted hR hJ hl (D := 4) le_rfl (by norm_num) (w := a L) rfl
  have hb (i : ℕ) := weighted hR hJ hl (D := if i = 0 then 5 else 4)
    (by split <;> norm_num) (by split <;> norm_num) (w := b L i) (by simp [b, ite_mul])
  have hj : 0 < j L := by linarith
  have hr : 0 < r L := by linarith
  have hw : 0 < W L := by unfold W; positivity
  have hu' (i : ℕ) : 0 ≤ U L i := by
    unfold U boardTail
    split <;> positivity
  have hv' (i : ℕ) : 0 ≤ V L i := by unfold V boardTail; positivity
  refine ⟨sum_nonneg (fun i _ => add_nonneg ha.1.le (hb i).1.le), ?_, ?_⟩
  · rw [← card_range n, ← nsmul_eq_mul, ← sum_const, card_range]
    apply sum_le_sum
    intro i _
    linarith [ha.2.1, (hb i).2.1]
  have h (i : ℕ) (hi : i ∈ range n) :
      exp ((U L i + j L * log (a L)) / W L) + exp ((V L i + j L * log (b L i)) / W L) ≤
      (a L + b L i) + (4.02 * (U L i + log (j L)) + 5.02 * (V L i + log (j L))) *
        (r L / j L) / W L := by
    have hu'' := ha.2.2 (U L i) (hu' i)
      (by linarith [single_le_sum (f := U L) (fun k _ => hu' k) hi])
    have hv'' := (hb i).2.2 (V L i) (hv' i)
      (by linarith [single_le_sum (f := V L) (fun k _ => hv' k) hi])
    have hx : 0 ≤ V L i + log (j L) := add_nonneg (hv' i) (log_nonneg (by linarith))
    refine (add_le_add hu'' hv'').trans ?_
    have h5 : (if i = 0 then (5 : ℝ) else 4) + 0.02 ≤ 5.02 := by split <;> norm_num
    unfold W
    grw [h5]
    exact le_of_eq (by ring)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, add_le_add_iff_left, ← sum_div, ← sum_mul, sum_add_distrib,
    ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  gcongr
  linarith

private lemma lower {S : ℝ} {n : ℕ} (hL : 0 < L) (hR : 10000 ≤ r L)
    (hJ : 100000 * r L ≤ j L) (hP : P L n ≤ r L / j L)
    (hs : 0 ≤ S) (hs' : S ≤ 0.002 * r L * (r L / j L)) :
    exp (P L n / W L) + (S + 0.99 * r L * (r L / j L) / W L) <
      exp ((Q L + j L * log (1 + S)) / W L) := by
  have hr : 0 < r L := by linarith
  have hj : 0 < j L := by linarith
  have hw : 0 < W L := by unfold W; positivity
  have hQ : 0.998 * r L * (r L / j L) ≤ Q L := by
    have h : j L + 0.499 / j L ≤ √(j L ^ 2 + 1) := by
      apply le_sqrt_of_sq_le
      field_simp
      nlinarith
    have he : 0.998 * r L * (r L / j L) = 2 * L * (0.499 / j L) := by
      rw [show 0.998 * r L * (r L / j L) = 2 * (r L) ^ 2 * (0.499 / j L) by ring,
        r, sq_sqrt hL.le]
    rw [he, Q]
    gcongr
    linarith
  have hg : r L / j L / W L ≤ 0.0001 := by
    rw [div_le_iff₀ hw]
    have h : r L / j L ≤ 0.0001 := by rw [div_le_iff₀ hj]; linarith
    unfold W
    linarith
  have hp := (exp_le_exp.mpr (div_le_div_of_nonneg_right hP hw.le)).trans
    (exp_small (by positivity) hg)
  have hl : 0.995 * r L * (r L / j L) ≤ Q L - log (1 + S) := by
    have : 0 < r L * (r L / j L) := by positivity
    linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + S)]
  rw [show (Q L + j L * log (1 + S)) / W L =
    log (1 + S) + (Q L - log (1 + S)) / W L by unfold W; field_simp; ring,
    exp_add, exp_log (by positivity)]
  have he := (add_one_le_exp _).trans'
    (add_le_add_left (div_le_div_of_nonneg_right hl hw.le) 1)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 + S))
  rw [mul_add, mul_one]
  have h' : 1.001 * (r L / j L / W L) + 0.99 * r L * (r L / j L) / W L <
      0.995 * r L * (r L / j L) / W L := by
    rw [← mul_div_assoc, ← add_div]
    apply (div_lt_div_iff_of_pos_right hw).mpr
    nlinarith [mul_pos hr (div_pos hr hj), mul_le_mul_of_nonneg_right hR (div_pos hr hj).le]
  linarith [mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ 0.995 * r L * (r L / j L) / W L)]

end Stair
open Stair

/-- After dividing by the total mass, the baseline terms cancel. The geometric
tails leave the first-order cost strictly below the available correction. -/
theorem stair_gap : ∀ᶠ L : ℝ in atTop, ∃ n : ℕ, 0 < n ∧
    exp ((Q L + j L * log (1 + ∑ i ∈ range n, (a L + b L i))) / W L) >
      exp (P L n / W L) + ∑ i ∈ range n, (exp ((U L i + j L * log (a L)) / W L) +
        exp ((V L i + j L * log (b L i)) / W L)) := by
  filter_upwards [eventually_ge_atTop (100000 : ℝ),
    (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop).eventually
      (eventually_ge_atTop (10000000000000000 : ℝ))] with L hL hz
  -- With this many steps the residual tails are O(r/j), while the accumulated
  -- logarithmic correction is small compared with the sum of step heights.
  let z := √(r L)
  let p := ⌈z⌉₊
  change 10000000000000000 ≤ z at hz
  have hz0 : 0 < z := by linarith
  have hL0 : 0 < L := by linarith
  have hzr : z ^ 2 = r L := sq_sqrt (sqrt_nonneg L)
  have hrL : r L ^ 2 = L := sq_sqrt hL0.le
  have hr : 10000 ≤ r L := by nlinarith
  have hj : 100000 * L ≤ j L := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 2 ≤ 10))
    nlinarith
  have hjr : 100000 * r L ≤ j L := by nlinarith
  have hj0 : 0 < j L := by linarith
  have hp : z ≤ p := Nat.le_ceil _
  have hp' : (p : ℝ) + 1 ≤ 2 * z := by linarith [Nat.ceil_lt_add_one hz0.le]
  have hpr : (p : ℝ) + 1 ≤ 0.0001 * r L := by nlinarith
  have hl : log (j L) ≤ 0.00001 * z := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < z / 10000000)
    rw [log_div hz0.ne' (by norm_num)] at h
    have he : log (j L) = 40 * log z := by
      unfold j z r
      rw [log_pow, log_sqrt (sqrt_nonneg L), log_sqrt hL0.le]
      norm_num
      ring
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000000)]
  have hl' : ((p + 1 : ℕ) : ℝ) * log (j L) ≤ 0.0001 * r L := by
    push_cast
    refine (mul_le_mul hp' hl (log_nonneg (by linarith)) (by positivity)).trans ?_
    nlinarith
  have hq : L ^ (1 / 4 : ℝ) ≤ p := by
    convert hp using 1
    unfold z r
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hL0.le]
    norm_num
  obtain ⟨hP, hu, hv⟩ := tails hr hq hpr hj0 (by linarith) (by linarith)
    ((div_le_iff₀ hj0).mpr (by linarith))
  obtain ⟨hs, hs', hc⟩ := cost hL0 hr hjr (by linarith) hl' hu hv
  refine ⟨p + 1, Nat.succ_pos _, lt_of_le_of_lt (add_le_add_right hc _)
    (lower hL0 hr hjr hP hs (hs'.trans ?_))⟩
  rw [← mul_assoc]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by unfold r; positivity)
  linarith

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
