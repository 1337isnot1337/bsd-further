/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Board
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A finite selector staircase

Use a quadratic horizon and a logarithmic number of steps. Each price has a
baseline equal to its selector weight. Cancel these baselines before
estimating the remaining cost, including the logarithmic corrections.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare
open Filter Real Finset

namespace Stair

def r (L : ℝ) := √L
def j (L : ℝ) := L ^ 2
def W (L : ℝ) := j L + 1
def t (L : ℝ) (i : ℕ) := 4 * ((i : ℝ) + 1) * r L
def a (L : ℝ) := exp (4 * r L / j L) - 1
def U (L : ℝ) (i : ℕ) :=
  (if i = 0 then 0.21 * r L + 97 else boardTail (r L) (t L (i - 1))) +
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

variable {L : ℝ}

private lemma tails {p : ℕ} (hR : 1000000 ≤ r L)
    (hp' : (p : ℝ) + 1 ≤ 0.0001 * r L) (hj : 0 < j L)
    (hlog : log (j L) ≤ p) (herr : 10 * L / j L ≤ 1) :
    P L (p + 1) ≤ r L / j L ∧
    ∑ i ∈ range (p + 1), (U L i + V L i) ≤ 0.248 * r L := by
  -- Equal increments give one geometric series. Its last term also bounds the residual.
  let z := exp (-r L / (r L / 2 + 1))
  have hd : 0 < r L / 2 + 1 := by linarith
  have hz₀ : 0 < z := exp_pos _
  have hz : z ≤ 0.136 := by
    have he := exp_bound_div_one_sub_of_interval (show (0 : ℝ) ≤ 0.001 by norm_num) (by norm_num)
    refine (exp_le_exp.mpr ?_).trans (show exp (-1 + (-1) + 0.001) ≤ 0.136 from ?_)
    · rw [div_le_iff₀ hd]
      linarith
    rw [exp_add, exp_add]
    exact (mul_le_mul (mul_self_le_mul_self (exp_pos _).le exp_neg_one_lt_d9.le) he
      (exp_pos _).le (by norm_num)).trans (by norm_num)
  have hq : z ^ 4 ≤ 0.001 := (pow_le_pow_left₀ hz₀.le hz 4).trans (by norm_num)
  let C := (r L / 2 + 1) * z ^ 2
  have hc : C ≤ 0.0093 * r L := by
    calc
      _ ≤ (r L / 2 + 1) * 0.136 ^ 2 := by unfold C; gcongr
      _ ≤ _ := by linarith
  have series (i : ℕ) : boardTail (r L) (t L i) = C * (z ^ 4) ^ i := by
    dsimp only [boardTail, t, C, z]
    simp only [← exp_nat_mul]
    rw [mul_assoc (r L / 2 + 1), ← exp_add]
    push_cast
    congr 2
    ring
  have sum (n : ℕ) : ∑ i ∈ range n, boardTail (r L) (t L i) ≤ 0.0094 * r L := by
    simp_rw [series]
    rw [← mul_sum]
    apply le_of_mul_le_mul_right _ (show 0 < 1 - z ^ 4 by linarith)
    rw [mul_assoc, geom_sum_mul_neg]
    refine (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans ?_
    exact hc.trans (by nlinarith only [hq, hR])
  constructor
  · unfold P
    rw [Nat.add_sub_cancel, series, ← add_mul, div_eq_mul_inv _ (j L), ← exp_log hj, ← exp_neg]
    refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
    unfold z
    rw [← exp_nat_mul, ← exp_nat_mul, exp_le_exp, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hd]
    push_cast
    nlinarith only [hR, hlog, Nat.cast_nonneg (α := ℝ) p]
  · have hc : ((p : ℝ) + 1) * (10 * L / j L) ≤ 0.0001 * r L :=
      (mul_le_of_le_one_right (by positivity) herr).trans hp'
    unfold U V
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    linarith [sum p, sum (p + 1)]

/-- Subtract the nominal selector weight before comparing costs. Multiplication by
the common width gives a quantity close to x(q − log x). -/
private def excess (L q x : ℝ) := W L * (exp ((q + j L * log x) / W L) - x)

private lemma excess_eq {x : ℝ} (hx : 0 < x) (q : ℝ) (hw : 0 < W L) :
    excess L q x = W L * x * (exp ((q - log x) / W L) - 1) := by
  rw [excess, show (q + j L * log x) / W L = log x + (q - log x) / W L by
    field_simp; unfold W; ring, exp_add, exp_log hx]
  ring

private lemma excess_le {x q b : ℝ} (hx : 0 < x) (hw : 0 < W L)
    (h : q - log x ≤ b) (hb : 0 ≤ b) (hb' : b ≤ 0.0001 * W L) :
    excess L q x ≤ 1.001 * x * b := by
  rw [excess_eq hx q hw]
  have e := (exp_le_exp.mpr (div_le_div_of_nonneg_right h hw.le)).trans
    (exp_small (by positivity) ((div_le_iff₀ hw).mpr hb'))
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right e 1) (by positivity : 0 ≤ W L * x)).trans ?_
  field_simp
  exact le_of_eq (by ring)

private lemma gap {n : ℕ} (hL : 0 < L) (hr : 10000 ≤ r L) (hj : 100000 * r L ≤ j L)
    (hl : log (j L) ≤ r L) (hn : (n : ℝ) * (1 + log (j L)) ≤ 0.00001 * r L)
    (hp : P L n ≤ r L / j L) (huv : ∑ i ∈ range n, (U L i + V L i) ≤ 0.248 * r L) :
    excess L (P L n) 1 + ∑ i ∈ range n, (excess L (U L i) (a L) + excess L (V L i) (a L)) <
      excess L (Q L) (1 + ∑ _i ∈ range n, (a L + a L)) := by
  have jp : 0 < j L := by linarith
  have rp : 0 < r L := by linarith
  have hw : 0 < W L := by unfold W; positivity
  have hq : 0.998 * r L * (r L / j L) ≤ Q L := by
    have e : j L + 0.499 / j L ≤ √(j L ^ 2 + 1) := by
      apply le_sqrt_of_sq_le
      field_simp
      nlinarith
    rw [show 0.998 * r L * (r L / j L) = 2 * r L ^ 2 * (0.499 / j L) by ring,
      r, sq_sqrt hL.le, Q]
    gcongr
    linarith
  have h1 : 1 / j L ≤ a L := by
    refine (div_le_div_of_nonneg_right (show 1 ≤ 4 * r L by linarith) jp.le).trans ?_
    unfold a
    linarith [add_one_le_exp (4 * r L / j L)]
  have ha : 0 < a L := lt_of_lt_of_le (by positivity) h1
  have hab : a L ≤ 4.01 * (r L / j L) := by
    have h := exp_small (x := 4 * r L / j L) (by positivity) ((div_le_iff₀ jp).mpr (by linarith))
    unfold a
    rw [mul_div_assoc] at h ⊢
    linarith [div_pos rp jp]
  have loga : -log (a L) ≤ log (j L) := by
    have h := log_le_log (by positivity) h1
    rw [log_div one_ne_zero jp.ne', log_one] at h
    linarith
  let S := ∑ _i ∈ range n, (a L + a L)
  have s : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have p := excess_le one_pos hw (q := P L n) (by simpa using hp : P L n - log 1 ≤ r L / j L)
    (by positivity) ((div_le_self rp.le (by linarith)).trans (by unfold W; linarith))
  have lift (u) (hu : 0 ≤ u) (uu : u ≤ r L) :
      excess L u (a L) ≤ 1.001 * a L * (u + log (j L)) :=
    excess_le ha hw (by linarith) (add_nonneg hu (log_nonneg (by linarith))) (by unfold W; linarith)
  have step (i : ℕ) (hi : i ∈ range n) :
      excess L (U L i) (a L) + excess L (V L i) (a L) ≤
        1.001 * a L * ((U L i + V L i) + 2 * log (j L)) := by
    have hu (i) : 0 ≤ U L i := by unfold U boardTail; split <;> positivity
    have hv (i) : 0 ≤ V L i := by unfold V boardTail; positivity
    have h := (single_le_sum (f := fun i => U L i + V L i)
      (fun i _ => add_nonneg (hu i) (hv i)) hi).trans huv
    exact (add_le_add (lift _ (hu i) (by linarith [hv i]))
      (lift _ (hv i) (by linarith [hu i]))).trans_eq (by ring)
  have u := sum_le_sum step
  conv_rhs at u => rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  -- Together the step costs and the final logarithmic loss use less than Q.
  have budget : S + 1.001 * a L * (0.248 * r L + n * (2 * log (j L))) ≤
      0.996 * r L * (r L / j L) := by
    unfold S
    rw [sum_const, card_range, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hn ha.le, mul_le_mul_of_nonneg_right hab rp.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha.le, mul_pos rp (div_pos rp jp)]
  have lo : Q L - S ≤ excess L (Q L) (1 + S) := by
    have slog : log (1 + S) ≤ S := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + S)]
    have small : S ≤ Q L := by
      have := log_nonneg (show 1 ≤ j L by linarith)
      have bound : S ≤ 0.996 * r L * (r L / j L) :=
        (le_add_of_nonneg_right (by positivity)).trans budget
      linarith [mul_pos rp (div_pos rp jp)]
    rw [excess_eq (by positivity) _ hw]
    have e := add_one_le_exp ((Q L - log (1 + S)) / W L)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_right e 1) (by positivity))
    rw [add_sub_cancel_right]
    field_simp
    linarith [mul_nonneg s (sub_nonneg.mpr (slog.trans small))]
  apply lt_of_lt_of_le _ lo
  linarith only [p, u, budget, hq, mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ 1.001 * a L),
    mul_le_mul_of_nonneg_right hr (div_pos rp jp).le, div_pos rp jp]

end Stair
open Stair

/-- The common baseline cancels because the selector weights add up. -/
theorem stair_gap {L : ℝ} (hL : 10 ^ 24 ≤ L) : ∃ n : ℕ, 0 < n ∧
    exp ((Q L + j L * log (1 + ∑ _i ∈ range n, (a L + a L))) / W L) >
      exp (P L n / W L) + ∑ i ∈ range n, (exp ((U L i + j L * log (a L)) / W L) +
        exp ((V L i + j L * log (a L)) / W L)) := by
  have hl : 0 < L := by linarith
  have hr : 10 ^ 12 ≤ r L := le_sqrt_of_sq_le (by linarith)
  have he : r L ^ 2 = L := sq_sqrt hl.le
  have hj : 100000 * L ≤ j L := by unfold j; nlinarith
  have hjr : 100000 * r L ≤ j L := by nlinarith
  have hj' : 0 < j L := by linarith
  -- With p = ceil(log j), the residual is O(r/j) while the entire
  -- logarithmic correction is bounded by the square of the number of steps.
  let p := ⌈log (j L)⌉₊
  let z := √(r L)
  have hz : 10 ^ 6 ≤ z := le_sqrt_of_sq_le (by linarith)
  have hz' : 0 < z := by linarith
  have ep : log (j L) ≤ p := Nat.le_ceil _
  have small : log (j L) + 2 ≤ 0.001 * z := by
    have e : log (j L) = 8 * log z := by
      unfold j z r
      rw [log_pow, log_sqrt (sqrt_nonneg L), log_sqrt hl.le]
      norm_num
      ring
    have a := log_le_sub_one_of_pos (by positivity : 0 < z / 10 ^ 5)
    rw [log_div hz'.ne' (by norm_num), log_pow] at a
    push_cast at a
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)]
  have pn : (p : ℝ) + 1 ≤ 0.001 * z := by
    linarith [show (p : ℝ) < log (j L) + 1 from Nat.ceil_lt_add_one (log_nonneg (by linarith))]
  have zsq : z ^ 2 = r L := sq_sqrt (sqrt_nonneg L)
  have hpr : (p : ℝ) + 1 ≤ 0.0001 * r L := by nlinarith
  have hn : ((p + 1 : ℕ) : ℝ) * (1 + log (j L)) ≤ 0.00001 * r L := by
    push_cast
    nlinarith [mul_self_le_mul_self (by positivity) pn,
      mul_le_mul_of_nonneg_left ep (show 0 ≤ (p : ℝ) + 1 by positivity)]
  obtain ⟨hp, huv⟩ := tails (by linarith) hpr hj' ep
    ((div_le_iff₀ hj').mpr (by linarith))
  have h := gap hl (by linarith) hjr (by linarith) hn hp huv
  unfold excess at h
  rw [log_one, mul_zero, add_zero] at h
  refine ⟨p + 1, Nat.succ_pos _, ?_⟩
  apply lt_of_mul_lt_mul_left _ (by unfold W; positivity : 0 ≤ W L)
  simp only [← mul_add, sub_add_sub_comm, ← mul_sum, sum_sub_distrib] at h
  linarith

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
