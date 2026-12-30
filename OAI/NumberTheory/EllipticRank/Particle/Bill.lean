/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Particle.Flow

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

def bill (y : g.Tape) (w : g.Cost) :=
  ∑ t ∈ range g.R, ∑ i, (y t i).eval (fun c => g.q t i c * w i c)

theorem bill_mono (y) {w z : g.Cost} (h : ∀ i c, w i c ≤ z i c) : g.bill y w ≤ g.bill y z :=
  sum_le_sum fun t _ =>
    sum_le_sum fun i _ => (y t i).mono fun c => mul_le_mul_of_nonneg_left (h i c) (g.Q_nonneg ..)

theorem bill_flat
    {y : g.Tape} (h : ∀ t, t < g.R → ∀ i, (y t i).eval (g.q t i) = (g.x t i).eval (g.q t i)) (z : ℝ)
    : g.bill y (fun _ _ => z) = g.R * z := by
  rw [show (g.R : ℝ) * z = ∑ _t ∈ range g.R, z by simp]
  refine sum_congr rfl fun t ht => ?_
  simp only [eval_mul_right, h t (mem_range.mp ht), q, g.eval_Q, ← sum_mul]
  rw [← FMeasure.eval_sum _ univ (fun a i => g.hit i a)]
  simp [hit, g.one]

theorem bill_float
    {y : g.Tape} {D : ℕ → g.Plan} (h : ∀ t, t < g.R → ∀ i, (y t i).toFMeasure = g.float D t i)
    {w : g.Cost} (hw : g.Box w)
    : g.bill y w ≤ ∑ t ∈ range g.R, (D t).eval (g.rival w) + g.n * g.M := by
  unfold bill rival
  simp only [FMeasure.eval_sum]
  rw [sum_comm, sum_comm (s := range g.R), n, ← nsmul_eq_mul, ← card_univ,
    ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have endpt : 0 ≤ (g.float D g.R i).eval (w i) :=
    (g.float D g.R i).nonneg fun c => zero_le_one.trans (hw i c).1
  have start : g.seed.eval (w i) ≤ g.M := (hw i Classical.ofNonempty).2
  rw [← sub_le_iff_le_add']
  have net := g.balance D g.R i (w i) (fun t => (y t i).toFMeasure) (fun t ht => h t ht i)
  exact net.trans_le ((sub_le_self _ endpt).trans start)
