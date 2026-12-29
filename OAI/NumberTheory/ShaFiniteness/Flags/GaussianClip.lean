/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Clipping and exponential tails

Control the displacement by two exponential moments at any scale at least one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Real

universe u

variable {X : Type u} [Flags X]

lemma dist_sq_clip (x : X) (a b : ℝ) : dist x (clip x a b) ^ 2 =
    ∫ t, (max (min t b) a - t) ^ 2 ∂displ 0 x := by
  obtain ⟨S, h, hx, hy⟩ := exists_maxFlat_pair x (clip x a b)
  obtain ⟨μ, k⟩ := h.scores
  have ex : μ.map (fun ω ↦ ω x) = displ 0 x := by simpa using k.map_eval hx
  have ey : μ.map (fun ω ↦ ω (clip x a b) - ω x) = displ x (clip x a b) := by
    simpa using k.map_diff hx hy
  rw [← displ_second (bt_tight _) (bt_tight _), ← ey, ← ex,
    integral_map (by fun_prop) (by fun_prop),
    integral_map (measurable_pi_apply x).aemeasurable (by fun_prop)]
  refine integral_congr_ae ?_
  have hb := h.anchor_mem b
  filter_upwards [k.ae_inf hx hb, k.ae_sup (h.inf_mem hx hb) (h.anchor_mem a),
    k.ae_anchor a, k.ae_anchor b] with ω h₁ h₂ h₃ h₄
  rw [clip, h₂, h₁, h₃, h₄]

/-- One pointwise bound for both unit-scale and steep exponential moments. -/
lemma clip_point_exp {M c : ℝ} (hM : 0 ≤ M) (hc : 1 ≤ c) (t : ℝ) :
    (max (min t M) (-M) - t)^2 ≤ 2 * exp (-(c*M)) * (exp (c*t) + exp (-c*t)) := by
  rcases le_total |t| M with ht | ht
  · obtain ⟨hl, hu⟩ := abs_le.mp ht
    rw [min_eq_left hu, max_eq_left hl, sub_self, zero_pow two_ne_zero]
    positivity
  -- On either tail the absolute clipping error is the excess over M.
  have error : |max (min t M) (-M) - t| = |t| - M := by grind
  rw [← sq_abs, error]
  calc
    (|t| - M) ^ 2 ≤ 2 * exp (|t| - M) := by
      linarith [quadratic_le_exp_of_nonneg (sub_nonneg.mpr ht)]
    _ ≤ 2 * exp (c * (|t| - M)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_mul_of_one_le_left (sub_nonneg.mpr ht) hc))
        (by norm_num)
    _ = 2 * exp (-(c*M)) * exp |c*t| := by
      rw [mul_assoc, ← exp_add, abs_mul, abs_of_nonneg (zero_le_one.trans hc), neg_add_eq_sub, mul_sub]
    _ ≤ _ := by rw [neg_mul]; exact mul_le_mul_of_nonneg_left (exp_abs_le _) (by positivity)

end OAI.NumberTheory.ShaFiniteness
