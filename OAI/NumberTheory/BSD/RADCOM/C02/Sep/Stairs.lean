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
def a (L : ℝ) := exp (4 * r L / j L) - 1
def U (L : ℝ) (i : ℕ) :=
  (if i = 0 then 0.205 * r L + L ^ (1 / 4 : ℝ) else boardTail (r L) (t L (i - 1))) +
    boardTail (r L) (t L i) + 10 * L / j L
def V (L : ℝ) (i : ℕ) :=
  boardTail (r L) (t L i) + boardTail (r L) (t L i) + 10 * L / j L
def P (L : ℝ) (n : ℕ) := boardTail (r L) (t L (n - 1)) + boardTail (r L) (t L (n - 1))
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

private lemma tail_bound (hR : 10000 ≤ r L) :
    boardTail (r L) (t L 0) ≤ 0.0096 * r L := by
  have hp : 0 < r L / 2 + 1 := by linarith
  have he : exp (0.01) ≤ 1.011 :=
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have he4 : exp (-(4 : ℝ)) ≤ 0.0186 := by
    exact_mod_cast exp_neg_bound (n := 4) (c := 0.0186) (by norm_num)
  have hh := mul_le_mul he4 he (exp_pos _).le (by norm_num)
  rw [← exp_add] at hh
  unfold boardTail t
  norm_num
  exact (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr
    ((div_le_iff₀ hp).mpr (by linarith))).trans hh) hp.le).trans (by linarith)

private lemma tails {p : ℕ} (hR : 10000 ≤ r L) (hp : L ^ (1 / 4 : ℝ) ≤ p)
    (hp' : (p : ℝ) + 1 ≤ 0.0001 * r L) (hj : 0 < j L)
    (hj1 : 1 ≤ j L) (hlog : log (j L) + 4 ≤ p) (herr : 10 * L / j L ≤ 1) :
    P L (p + 1) ≤ r L / j L ∧
    ∑ i ∈ range (p + 1), (U L i + V L i) ≤ 0.245 * r L := by
  have ht := tail_bound hR
  have sum (n : ℕ) := tail_sum (f := fun i => boardTail (r L) (t L i))
    (fun i => by unfold boardTail r; positivity)
    (fun i => by rw [show t L (i + 1) = t L i + 4 * r L by unfold t; push_cast; ring]
                 exact tail_step hR _) n
  constructor
  · have h : boardTail (r L) (t L p) ≤ (r L / 2 + 1) * (0.001 / j L) := by
      unfold boardTail
      rw [div_eq_mul_inv _ (j L), ← exp_log hj, ← exp_neg]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have he : exp (-(7 : ℝ)) ≤ 0.001 := by
        exact_mod_cast exp_neg_bound (n := 7) (c := 0.001) (by norm_num)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
      rw [← exp_add, exp_le_exp, div_le_iff₀ (by linarith : 0 < r L / 2 + 1)]
      unfold t
      have : 0 ≤ log (j L) := log_nonneg hj1
      nlinarith
    unfold P
    simp only [Nat.add_sub_cancel]
    refine (add_le_add h h).trans ?_
    field_simp
    linarith
  · have hc : ((p : ℝ) + 1) * (10 * L / j L) ≤ 0.0001 * r L :=
      (mul_le_of_le_one_right (by positivity) herr).trans hp'
    unfold U V
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linarith [sum p, sum (p + 1)]

/-- Both moves use the same weight. Sum the first-order corrections directly. -/
private lemma cost {n : ℕ} (hL : 0 < L) (hR : 10000 ≤ r L) (hJ : 100000 * r L ≤ j L)
    (hl : log (j L) ≤ r L) (hl' : (n : ℝ) * log (j L) ≤ 0.0001 * r L)
    (huv : ∑ i ∈ range n, (U L i + V L i) ≤ 0.245 * r L) :
    0 ≤ ∑ _i ∈ range n, (a L + a L) ∧
    ∑ _i ∈ range n, (a L + a L) ≤ (n : ℝ) * (12 * (r L / j L)) ∧
    ∑ i ∈ range n, (exp ((U L i + j L * log (a L)) / W L) +
      exp ((V L i + j L * log (a L)) / W L)) ≤
      ∑ _i ∈ range n, (a L + a L) + 0.99 * r L * (r L / j L) / W L := by
  have hj : 0 < j L := by linarith
  have hr : 0 < r L := by linarith
  have hw : 0 < W L := by unfold W; positivity
  have ha : 1 / j L ≤ a L := by
    have h : 1 / j L ≤ 4 * r L / j L := by gcongr; linarith
    unfold a
    linarith [add_one_le_exp (4 * r L / j L)]
  have hp : 0 < a L := lt_of_lt_of_le (by positivity) ha
  have hb : a L ≤ 4.01 * (r L / j L) := by
    unfold a
    have he := exp_small (x := 4 * r L / j L) (by positivity) ((div_le_iff₀ hj).mpr (by linarith))
    rw [mul_div_assoc] at he ⊢
    linarith [div_pos hr hj]
  have hlw : -log (a L) ≤ log (j L) := by
    have h := log_le_log (by positivity) ha
    rw [log_div (by norm_num) hj.ne', log_one] at h
    linarith
  have bound (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ r L) :
      exp ((u + j L * log (a L)) / W L) ≤
        a L + 4.02 * (u + log (j L)) * (r L / j L) / W L := by
    have huj : 0 ≤ u + log (j L) := add_nonneg hu (log_nonneg (by linarith))
    rw [show (u + j L * log (a L)) / W L = log (a L) + (u - log (a L)) / W L by
      unfold W; field_simp; ring, exp_add, exp_log hp]
    have h := (exp_le_exp.mpr (div_le_div_of_nonneg_right
      (show u - log (a L) ≤ u + log (j L) by linarith) hw.le)).trans
        (exp_small (by positivity) ((div_le_iff₀ hw).mpr (by unfold W; linarith)))
    refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
    rw [mul_add, mul_one, add_le_add_iff_left]
    grw [hb]
    have h₀ : 0 ≤ (u + log (j L)) * (r L / j L) / W L := by positivity
    linear_combination 0.00599 * h₀
  refine ⟨sum_nonneg (fun _ _ => by positivity), ?_, ?_⟩
  · rw [sum_const, card_range, nsmul_eq_mul]
    gcongr
    linarith [div_pos hr hj]
  have hu (i : ℕ) : 0 ≤ U L i := by unfold U boardTail; split <;> positivity
  have hv (i : ℕ) : 0 ≤ V L i := by unfold V boardTail; positivity
  have h (i : ℕ) (hi : i ∈ range n) :
      exp ((U L i + j L * log (a L)) / W L) + exp ((V L i + j L * log (a L)) / W L) ≤
        a L + a L + 4.02 * ((U L i + V L i) + 2 * log (j L)) * (r L / j L) / W L := by
    have hi' := (single_le_sum (f := fun k => U L k + V L k)
      (fun k _ => add_nonneg (hu k) (hv k)) hi).trans huv
    refine (add_le_add (bound _ (hu i) (by linarith [hv i]))
      (bound _ (hv i) (by linarith [hu i]))).trans_eq ?_
    ring
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, add_le_add_iff_left, ← sum_div, ← sum_mul, ← mul_sum,
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  apply div_le_div_of_nonneg_right _ hw.le
  apply mul_le_mul_of_nonneg_right _ (div_pos hr hj).le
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
    exp ((Q L + j L * log (1 + ∑ _i ∈ range n, (a L + a L))) / W L) >
      exp (P L n / W L) + ∑ i ∈ range n, (exp ((U L i + j L * log (a L)) / W L) +
        exp ((V L i + j L * log (a L)) / W L)) := by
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
  obtain ⟨hP, huv⟩ := tails hr hq hpr hj0 (by linarith) (by linarith)
    ((div_le_iff₀ hj0).mpr (by linarith))
  obtain ⟨hs, hs', hc⟩ := cost hL0 hr hjr (by linarith) hl' huv
  refine ⟨p + 1, Nat.succ_pos _, lt_of_le_of_lt (add_le_add_right hc _)
    (lower hL0 hr hjr hP hs (hs'.trans ?_))⟩
  rw [← mul_assoc]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by unfold r; positivity)
  linarith

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
