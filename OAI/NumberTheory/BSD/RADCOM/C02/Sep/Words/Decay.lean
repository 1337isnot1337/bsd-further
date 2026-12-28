/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Words.Word
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Pay

/-! The tail trajectory on the scale 4h is uniformly summable. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WordPanel
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil AR G
open C02 OAI.NumberTheory.BSD.RADCOM.Sep Sep.Hall QBox Real Filter
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] (f : Fare)

lemma mass_upper (y : QBox A A) [Nonempty y.C] (hy : y.Full) :
    f.w y ≤ f.h * log (mass f.h y) := by
  let p (c : y.C) : (A → ℚ) →ₗ[ℚ] (A → ℚ) :=
    { toFun := fun v i => ∑ a, v a * y.col c a i
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  refine (f.w_call (full_outer A) hy y.s p ?_).trans (by rw [Fare.w_outer, zero_add]; exact le_rfl)
  intro z hz
  refine le_of_columns fun c => ?_
  have h := column_le (hz c) ()
  change z.Has _ (0 + y.s c) at h
  rw [zero_add] at h
  exact h.like fun a i => by simp [QBox.shift, pass, p, outer]

lemma decay (v : QBox A A) (hv : mass f.h v ≤ 1e-13)
    (hh : f.h ≤ 1) : Fare.Decay fun q => f.w (Fare.trail (outer A) v (4 * f.h * q)) := by
  intro q hq
  let y := Fare.trail (outer A) v (4 * f.h * q)
  have he : mass f.h y = 1 + mass f.h v * exp (-(4 * q)) := by
    have r (c) : exp ((v.s c + -(4 * f.h * q)) / f.h) = exp (v.s c / f.h) * exp (-(4 * q)) := by
      rw [add_div, exp_add, show -(4 * f.h * q) / f.h = -(4 * q) by have := f.pos; field_simp]
    simp [y, Fare.trail, concat, outer, mass, QBox.shift, r, Finset.sum_mul]
  have u := f.pos
  have b : f.w y ≤ 1e-13 * exp (-(4 * q)) := by
    have : Nonempty y.C := ⟨.inl ()⟩
    refine (mass_upper f y ((full_outer _).concat _)).trans ?_
    rw [he]
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (by unfold mass; positivity)) u.le).trans ?_
    rw [add_sub_cancel_left, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (by unfold mass; positivity)
      hh).trans hv) (by positivity)
  have t : (2 + q) ^ 4 ≤ exp (4 * (1 + q)) := by
    rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (1 + q)]) _
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2 + q) ^ 4)).trans
    ((mul_le_mul_of_nonneg_right t (by positivity)).trans ?_)
  rw [mul_left_comm, ← exp_add, show 4 * (1 + q)+-(4 * q) = 4 by ring,
    show (4 : ℝ) = ↑(8 : ℕ) * 0.5 by norm_num, exp_nat_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le
    (exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 0.5) (by norm_num)) 8)
      (by norm_num : (0 : ℝ) ≤ 1e-13)).trans (by norm_num)
end OAI.NumberTheory.BSD.RADCOM.WordPanel
