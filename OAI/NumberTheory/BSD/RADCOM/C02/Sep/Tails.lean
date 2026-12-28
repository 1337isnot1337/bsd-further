/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Gate

/-!
# Short switches

The penalty for the less likely branch is spent over a short initial
segment of each wire. The remaining distance costs only the ordinary wire
price, with a small diagonal correction when the preferred wirings differ.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare

open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft soft_add_const)
open Real
open scoped Classical

variable (f : Fare) (R : Type) [Fintype R] [Nonempty R]

lemma hyp_excess {x h : ℝ} (hx : 0 < x) :
    2 * (√(x ^ 2 + h ^ 2) - x) ≤ h ^ 2 / x := by
  rw [le_div_iff₀ hx]
  nlinarith [sq_sqrt (show 0 ≤ x ^ 2 + h ^ 2 by positivity), sq_nonneg (√(x ^ 2 + h ^ 2) - x)]

private lemma binary_bound (w z : ℝ) (hw : 0 < w) (i : Bool) :
    (soft w fun e : Bool => ↑(if xor i e then z else (0 : ℝ))) ≤ ↑(w * exp (z / w)) := by
  rw [soft_real hw, WithBot.coe_le_coe]
  apply mul_le_mul_of_nonneg_left _ hw.le
  have h : (∑ e : Bool, exp ((if xor i e then z else 0) / w)) = 1 + exp (z / w) := by
    cases i <;> simp [add_comm]
  rw [h]
  linarith [log_le_sub_one_of_pos (show 0 < 1 + exp (z / w) by positivity)]

lemma short_price {a b u v : Site} (i : Bool) {L r m : ℝ}
    (hL : log (Nat.card R) = L) (hr : 0 < r) (hl : r ^ 2 = L) (hm : m = f.h * r / 2)
    (hw : width {a, b, u, v} = m + f.h)
    (hd : ∀ e : Bool, dist a (if e then v else u) + dist b (if e then u else v) =
      if xor i e then 2 * √(m ^ 2 + f.h ^ 2) else 2 * m)
    (t : ℝ) :
    f.toll R a b u v (fun e => penalty (f.h * t) (xor i e)) ≤
      ↑(2 * m * L + f.h * boardTail r t : ℝ) := by
  have hh := f.pos
  have hpos : 0 < m := hm.symm ▸ by positivity
  let z := 2 * (√(m ^ 2 + f.h ^ 2) - m) * L - f.h * t
  have he (e : Bool) : penalty (f.h * t) (xor i e) +
      (dist a (if e then v else u) + dist b (if e then u else v)) * log (Nat.card R) =
      (if xor i e then z else 0) + 2 * m * L := by
    rw [hd, hL, penalty]
    unfold z
    split <;> ring
  refine (f.gate_upper R a b u v _).trans ?_
  simp_rw [he, hw, WithBot.coe_add]
  rw [soft_add_const, add_comm (↑(2 * m * L) : WithBot ℝ)]
  apply add_le_add_left
  refine (binary_bound _ _ (by positivity) i).trans ?_
  rw [WithBot.coe_le_coe, boardTail, ← mul_assoc, show f.h * (r / 2 + 1) = m + f.h by rw [hm]; ring]
  rw [mul_le_mul_iff_right₀ (by positivity), exp_le_exp,
    show m + f.h = f.h * (r / 2 + 1) by rw [hm]; ring,
    ← div_div, div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ hh]
  have hel : 2 * (√(m ^ 2 + f.h ^ 2) - m) * L ≤ 2 * r * f.h := by
    refine (mul_le_mul_of_nonneg_right (hyp_excess hpos) (show 0 ≤ L by rw [← hl]; positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos, hm, ← hl]
    exact le_of_eq (by ring)
  unfold z
  linarith

def port (a : ℝ) (i : Bool) : Site := if i then hub a + cloud 1 f.z else hub a

lemma port_dist (a b : ℝ) (i j : Bool) :
    dist (f.port a i) (f.port b j) =
      if i = j then |a - b| else √((a - b) ^ 2 + f.h ^ 2) := by
  cases i <;> cases j <;> simp [port, dist_hub, diag_dist]
  rw [dist_comm, diag_dist, sub_sq_comm]

lemma short_gate (a b : ℝ) (i : Bool) {L r m : ℝ}
    (hL : log (Nat.card R) = L) (hr : 0 < r) (hl : r ^ 2 = L) (hm : m = f.h * r / 2)
    (hd : |a - b| = m) (t : ℝ) :
    f.toll R (hub a) (hub a + cloud 1 f.z) (f.port b i) (f.port b (!i))
      (fun e => penalty (f.h * t) (xor i e)) ≤
      ↑(2 * m * L + f.h * boardTail r t : ℝ) := by
  refine f.short_price R i hL hr hl hm ?_ ?_ t
  · have hh : ‖cloud 1 f.z‖ = f.h := by simp [cloud, h]
    cases i
    · simp [port, rect_width, dist_hub, hd, hh]
    · simp only [port, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      rw [Finset.pair_comm (hub b + cloud 1 f.z), rect_width, dist_hub, hd, hh]
  · have hq : (a - b) ^ 2 = m ^ 2 := by rw [← hd, sq_abs]
    change ∀ e : Bool, dist (f.port a false) _ + dist (f.port a true) _ = _
    intro e
    cases i <;> cases e <;> simp [port_dist, hq, hd, two_mul]

lemma short_length {L : ℝ} (hl : 32 ≤ L) :
    6 * (f.h * √L / 2) ≤ f.h * L ^ 10 := by
  have hr : √L ≤ L := by rw [sqrt_le_iff]; constructor <;> nlinarith
  have h : 3 * √L ≤ L ^ 10 :=
    (show 3 * √L ≤ L ^ 2 by nlinarith).trans (pow_le_pow_right₀ (by linarith) (by decide))
  linarith [mul_le_mul_of_nonneg_left h f.pos.le]

omit [Nonempty R] in
/-- Move both labels across a long interval. They may start together or on separate
rails. Only a change of rail incurs a diagonal correction. -/
lemma port_move {L a b : ℝ} (hp : 0 < L) (hL : log (Nat.card R) = L)
    (hmid : f.h * L ^ 10 / 2 ≤ b - a) (u v : Site) (i j : Bool) (x : Bool → ℝ) :
    f.toll R u v (f.port b i) (f.port b (!i)) x ≤
      f.toll R u v (f.port a false) (f.port a j) x +
      ↑(2 * (b - a) * L + (if i || !j then f.h * (10 * L / L ^ 10) else 0) : ℝ) := by
  have hh := f.pos
  have hpos : 0 < b - a := lt_of_lt_of_le (by positivity) hmid
  refine (f.extend R _ _ _ _ _ _ _).trans (add_le_add le_rfl ?_)
  rw [WithBot.coe_le_coe, hL, port_dist, port_dist, ← neg_sub b a, abs_neg, abs_of_pos hpos, neg_sq]
  have h := (hyp_excess (h := f.h) hpos).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmid)
  have cost : f.h ^ 2 / (f.h * L ^ 10 / 2) * L ≤ f.h * (10 * L / L ^ 10) := by
    field_simp
    norm_num
  have err := (mul_le_mul_of_nonneg_right h hp.le).trans cost
  have pos : 0 < f.h * (10 * L / L ^ 10) := by positivity
  cases i <;> cases j <;> simp <;> linarith

lemma board_suppressed {L : ℝ} (hl : 32 ≤ L) (he : log (Fintype.card R) = L)
    (i : Bool) (s t : ℝ) :
    let J := f.h * L ^ 10
    let r := √L
    f.boardPrice R J (penalty (f.h * s)) (fun e => penalty (f.h * t) (xor i e)) ≤
      ↑(2 * J * L +
        f.h * (boardTail r s + boardTail r t + if i then 10 * L / L ^ 10 else 0) : ℝ) := by
  intro J r
  let m := f.h * r / 2
  have hh := f.pos
  have hp : 0 < L := by linarith
  have hr : 0 < r := sqrt_pos.mpr hp
  have hq : r ^ 2 = L := sq_sqrt hp.le
  have hL : log (Nat.card R) = L := by rwa [Nat.card_eq_fintype_card]
  have hm : 0 < m := by unfold m; positivity
  have left := f.short_gate R 0 m false hL hr hq (m := m) rfl
    (by rw [zero_sub, abs_neg, abs_of_pos hm]) s
  have right := f.short_gate R J (J - m) i hL hr hq (m := m) rfl
    (by rw [sub_sub_cancel, abs_of_pos hm]) t
  have small : 6 * m ≤ J := f.short_length hl
  have span : J / 2 ≤ J - m - m := by linarith
  have endL := (f.port_move R hp hL span (hub 0) (hub 0 + cloud 1 f.z) i true _).trans
    (add_le_add left le_rfl)
  have hz : hub 0 = 0 := by simp [hub]
  have hc : cloud 1 0 = 0 := by simp [cloud]
  simp only [hz, zero_add, Bool.false_xor, Bool.not_true, Bool.or_false] at endL
  refine (f.glue R J (f.port (J - m) i) (f.port (J - m) (!i)) _ _).trans ?_
  rw [hc]
  refine (add_le_add endL right).trans ?_
  rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
  split <;> exact le_of_eq (by ring)
end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
