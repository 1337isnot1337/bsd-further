/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Particle.Bill

/-!
# A first-order test for conditional probabilities

Replacing a tape can change the measure used to average squared errors.
The tangent identity below works under that new measure. Matching a single
row test per task leaves only the quadratic remainder.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

theorem Rpos : 0 < (g.R : ℝ) := by exact_mod_cast (show 0 < g.R by have := g.ok.two; omega)

def loss (x : g.Lots) t i := (x i).eval fun c => (g.Q x i c - g.q t i c) ^ 2

def tangent (x : g.Lots) (t i) (a : g.Row) :=
  let err := g.Q x i (a i) - g.q t i (a i)
  (2 * (g.hit i a - g.q t i (a i)) - err) * err

/-- Conditional on `a i = c`, the tangent averages to `(2v - u) * u`,
where `u` and `v` are the old and new errors at `c`. Use `v² = (2v - u)u + (v - u)²`. -/
private theorem loss_eq (x z : g.Lots) t i :
    g.loss z t i = (joint z).eval (g.tangent x t i) +
      (z i).eval (fun c => (g.Q z i c - g.Q x i c) ^ 2) := by
  rw [resample z z i (fun _ _ => rfl), ← FMeasure.eval_add]
  refine (z i).congr fun c _ => ?_
  simp only [tangent, Function.update_self, eval_mul_right, FMeasure.eval_sub,
    FMeasure.eval_mul, FProb.eval_const, Q]
  ring

theorem loss_step (x z : g.Lots) t i {δ : ℝ}
    (keep : (joint z).eval (g.tangent x t i) = (joint x).eval (g.tangent x t i))
    (small : ∀ c, |g.Q z i c - g.Q x i c| ≤ δ) :
    g.loss z t i ≤ g.loss x t i + δ ^ 2 := by
  rw [g.loss_eq x z, keep, g.loss_eq x x]
  simp
  refine eval_le _ fun c => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (small c) _

/-- Cauchy–Schwarz converts the squared error bound into a charge of `M / R` per task. -/
theorem incur_le (x : g.Lots) (t) {w : g.Cost} (hw : g.Box w)
    (h : ∀ i, g.loss x t i ≤ 1 / (g.R : ℝ) ^ 2) :
    (joint x).eval (g.incur w) ≤
      (∑ i, (x i).eval (fun c => g.q t i c * w i c)) + g.n * (g.M / g.R) := by
  rw [incur_joint, n, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sub_le_iff_le_add', ← FMeasure.eval_sub]
  simp only [← sub_mul]
  apply le_of_sq_le_sq _ (div_nonneg g.Mpos.le g.Rpos.le)
  refine ((x i).cs _ _).trans ?_
  rw [div_pow, div_eq_inv_mul, ← one_div]
  exact mul_le_mul (h i)
    (eval_le _ (fun c => pow_le_pow_left₀ (zero_le_one.trans (hw i c).1) (hw i c).2 _))
    ((x i).nonneg fun _ => sq_nonneg _) (by positivity)
