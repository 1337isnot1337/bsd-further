/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Card

/-!
# The budget estimate

An upper bound on excess cost per unit perturbation of the scores, including
the nuisance row cost. Only the covariance contributes at leading order.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge.Budget
open Real

/-- Above the quadratic scale we can pay for the entire exponential tail.
For small arguments use the unit-interval Taylor bound, and for large
positive ones use the tangent at x instead of the tangent at zero. -/
private lemma exp_compare (x y : ℝ) (h : x ^ 2 ≤ y) :
    exp x - exp y ≤ x - y + x ^ 2 := by
  rcases le_or_gt |x| 1 with h₁ | h₁
  · linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le h₁)).2, add_one_le_exp y]
  rcases lt_abs.mp h₁ with hx | hx
  · have t := mul_le_mul_of_nonneg_right (add_one_le_exp (y - x)) (exp_pos x).le
    rw [← exp_add, sub_add_cancel] at t
    have u := le_mul_of_one_le_right (show 0 ≤ y - x by nlinarith)
      (one_le_exp (by linarith : 0 ≤ x))
    nlinarith only [t, u, sq_nonneg x]
  · nlinarith [exp_le_one_iff.mpr (by linarith : x ≤ 0), add_one_le_exp y]

/-- A polynomial loss for scores bounded by Z and perturbations bounded by b. -/
public def loss (Z b : ℝ) := b ^ 2 + (2 * Z) ^ 2 * b

public lemma loss_nonneg (Z : ℝ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ loss Z b := by
  unfold loss
  positivity

section
variable {q r f z Z w b : ℝ}

private lemma entry (hq : 0 ≤ q) (hr : q ^ 2 ≤ r)
    (hf : 0 ≤ f) (hz : |z| ≤ Z) (hw : |w| ≤ b) :
    exp (q * Z) * (exp (q * z + r * w) -
      exp (r * (q * f + r * loss Z b)) * exp (q * z))
    ≤ r * ((1 + q * Z) * w + q * (z * w) - q * f) := by
  have r0 := (sq_nonneg q).trans hr
  have b0 := (abs_nonneg w).trans hw
  let y := q * (Z + z)
  have hy : 0 ≤ y := mul_nonneg hq (by linarith [(abs_le.mp hz).1])
  have score : y ^ 2 ≤ r * (2 * Z) ^ 2 := by
    unfold y
    rw [mul_pow]
    gcongr
    · linarith [(abs_le.mp hz).1]
    · linarith [(abs_le.mp hz).2]
  -- Keep the exponential weight on the error. It cancels with the budget weight.
  have err : exp y - (1 + y) ≤ exp y * (r * (2 * Z) ^ 2) := by
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add, neg_add_cancel, exp_zero] at t
    linarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ 1 + y by positivity),
      mul_le_mul_of_nonneg_left score (exp_pos y).le]
  have ew := (mul_le_mul_of_nonneg_left ((le_abs_self w).trans hw)
    (show 0 ≤ exp y - (1 + y) by linarith [add_one_le_exp y])).trans
    (mul_le_mul_of_nonneg_right err b0)
  have h₁ : (r * w) ^ 2 ≤ r ^ 2 * b ^ 2 := by
    rw [mul_pow, ← sq_abs w]
    gcongr
  have h₂ : (r * w) ^ 2 ≤ r * (q * f + r * loss Z b) := by
    unfold loss
    rw [mul_add, ← mul_assoc r r, ← sq, mul_add]
    exact le_add_of_nonneg_of_le (by positivity) (h₁.trans (le_add_of_nonneg_right (by positivity)))
  rw [exp_add, mul_comm (exp (r * _)), ← mul_sub (exp (q * z)), ← mul_assoc,
    ← exp_add, ← mul_add]
  apply (mul_le_mul_of_nonneg_left (exp_compare _ _ h₂) (exp_pos y).le).trans
  have fee := le_mul_of_one_le_left (show 0 ≤ r * q * f by positivity) (one_le_exp hy)
  have pert := mul_le_mul_of_nonneg_left h₁ (exp_pos y).le
  unfold loss y at *
  linarith only [fee, mul_le_mul_of_nonneg_left ew r0, pert]

end

variable {I : Type} [Fintype I] [Nonempty I] {z w : I → ℝ} {f Z b q r : ℝ}

private lemma diff (hq : 0 ≤ q) (hr : q ^ 2 ≤ r)
    (hf : 0 ≤ f) (hz : ∀ i, |z i| ≤ Z) (hw : ∀ i, |w i| ≤ b)
    (zero : ∑ i, w i = 0) (fee : ∑ i, z i * w i ≤ Fintype.card I * f) :
    log (∑ i, exp (q * z i + r * w i)) ≤
      r * (q * f + r * loss Z b) + log (∑ i, exp (q * z i)) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => entry hq hr hf (hz i) (hw i))
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, zero, mul_zero,
    zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply (log_le_iff_le_exp (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)).mpr
  rw [exp_add, exp_log (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty), ← sub_nonpos]
  apply (mul_le_mul_iff_right₀ (exp_pos (q * Z))).mp
  rw [mul_zero]
  refine h.trans (mul_nonpos_of_nonneg_of_nonpos ((sq_nonneg _).trans hr) ?_)
  linarith only [mul_le_mul_of_nonneg_left fee hq]

public theorem upper
    {U s J L c : ℝ}
    (hu : 0 < U) (hs : 0 < s) (hs' : s ≤ 1) (hj : 1 ≤ J) (hl : J ^ 2 ≤ L) (hc : 0 ≤ c)
    (hf : 0 ≤ f) (hz : ∀ i, |z i| ≤ Z) (hw : ∀ i, |w i| ≤ b) (zero : ∑ i, w i = 0)
    (fee : ∑ i, z i * w i ≤ Fintype.card I * f)
    : let H := U / s * L * J
      let a := fun i => U / s * L * z i
      let budget := U / J * (f + (loss Z b + c) / √J)
      ∃ u : ℝ, 1 ≤ u ∧ lse H (fun i => a i + u * (U * w i)) - lse H a + U / s * c ≤ u * budget := by
  intro H a budget
  let u := L / (s * √J)
  let q := 1 / J
  let r := 1 / (J * √J)
  have jp := zero_lt_one.trans_le hj
  have lp := (sq_pos_of_pos jp).trans_le hl
  have hp : 0 < H := by unfold H; positivity
  have sj : √J ≤ J := sqrt_le_iff.mpr ⟨jp.le, by nlinarith⟩
  refine ⟨u, (le_div_iff₀ (by positivity)).mpr ?_, ?_⟩
  · rw [one_mul]
    exact (mul_le_of_le_one_left (sqrt_nonneg J) hs').trans
      (sj.trans ((show J ≤ J ^ 2 by nlinarith).trans hl))
  have an i : a i / H = q * z i := by
    unfold a H q
    field_simp
  have wn i : u * (U * w i) / H = r * w i := by
    unfold u H r
    field_simp
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : q ^ 2 ≤ r := by
    unfold q r
    rw [div_pow, one_pow, sq]
    gcongr
  have dh := diff hq hr hf hz hw zero fee
  have bet : H * (r * (q * f + r * loss Z b)) + L / J ^ 2 * (U / s * c) = u * budget := by
    unfold H r q u budget
    field_simp
    rw [sq_sqrt jp.le]
    ring
  simp only [lse, add_div, an, wn]
  rw [← bet, ← mul_sub]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr dh) hp.le)
    (le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).mpr hl))

public theorem lower
    {d s U : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hu : 0 ≤ U)
    (sign : ∀ q : ℝ, 0 ≤ q → 0 ≤ ∑ i, exp (q * z i) * w i)
    : lse d (fun i => s * z i) ≤ lse d (fun i => s * z i + U * w i) := by
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply log_le_log (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)
  apply sub_nonneg.mp
  refine (mul_nonneg (div_nonneg hu hd.le) (sign (s / d) (div_nonneg hs hd.le))).trans ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [add_div, exp_add, mul_div_right_comm, mul_div_right_comm U, mul_left_comm (U / d)]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (U / d * w i))
    (exp_pos (s / d * z i)).le]

end OAI.NumberTheory.BSD.RADCOM.Charge.Budget
