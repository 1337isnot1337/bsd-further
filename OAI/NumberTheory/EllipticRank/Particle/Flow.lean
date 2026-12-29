/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Particle.Game

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

def arrivals (D : g.Plan) i := D.toFMeasure.bind fun a => g.challenge a i

/-- Generic inventory update with given reference x and presented row law D. -/
def rise (x : g.Lots) (D : g.Plan) (i : g.I) (μ : FMeasure g.C) : FMeasure g.C :=
  let keep := μ.density (fun c => 1 - g.Q x i c) (fun _ _ => sub_nonneg.mpr (g.Q_le ..))
  -- sum as bind (also cf MeasureOps)
  (FMeasure.count univ).bind fun b : Bool => if b then keep else g.arrivals D i

theorem eval_rise x D i μ f
    : (g.rise x D i μ).eval f
      = μ.eval (fun c => (1 - g.Q x i c) * f c) + (g.arrivals D i).eval f := by
  simp [rise]

def advance (x : g.Lots) : g.Lots := fun i => ⟨
  g.rise x (joint x) i (x i).toFMeasure,
  by
    rw [FMeasure.mass, g.eval_rise]
    simp only [mul_one, FMeasure.eval_sub, FProb.eval_const, g.eval_Q]
    exact sub_add_cancel _ _
⟩

def seed : FProb g.C := .dirac Classical.ofNonempty

/-- Reference flow. -/
def x : g.Tape
  | 0 => fun _ => g.seed
  | t + 1 => g.advance (x t)

abbrev q t := g.Q (g.x t)
abbrev dense t := joint (g.x t)

/-- Flow using presentations D. A priori masses can drift. -/
def float (D : ℕ → g.Plan) : ℕ → g.I → FMeasure g.C
  | 0 => fun _ => g.seed.toFMeasure
  | t + 1 => fun i => g.rise (g.x t) (D t) i (float D t i)

/-- At each task, the remaining stock and all past expenditures account
for the seed and all arrivals. The test can be a cost or a color indicator. -/
theorem balance (D : ℕ → g.Plan) (t : ℕ) (i : g.I) (f : g.C → ℝ) :
    (g.float D t i).eval f +
        ∑ s ∈ range t, (g.float D s i).eval (fun c => g.q s i c * f c) =
      g.seed.eval f + ∑ s ∈ range t, (g.arrivals (D s) i).eval f := by
  induction t with
  | zero => simp [float]
  | succ t ih =>
    rw [sum_range_succ, sum_range_succ, float, eval_rise]
    simp only [sub_mul, one_mul, FMeasure.eval_sub, q] at *
    linarith

theorem card_float
    (D : ℕ → g.Plan) (d : ℕ) (h : ∀ t, t < g.R → (D t).supp.card ≤ d) (t) (ht : t ≤ g.R) (i)
    : (g.float D t i).supp.card ≤ 1 + t * (d * g.R) := by
  let supply := (FMeasure.count (range t)).bind fun s => g.arrivals (D s) i
  have sub : (g.float D t i).supp ⊆ insert Classical.ofNonempty supply.supp := by
    intro c hc
    rw [mem_insert, FMeasure.mem_supp_iff_pos]
    refine or_iff_not_imp_left.mpr fun notSeed => ?_
    let f (b : g.C) : ℝ := if c = b then 1 else 0
    have pos : 0 < (g.float D t i).eval f := (FMeasure.mem_supp_iff_pos _).mp hc
    have spent s : 0 ≤ (g.float D s i).eval (fun b => g.q s i b * f b) := by
      refine (g.float D s i).nonneg fun b => mul_nonneg (g.Q_nonneg ..) ?_
      unfold f
      positivity
    have supplied : 0 < g.seed.eval f + ∑ s ∈ range t, (g.arrivals (D s) i).eval f := by
      rw [← g.balance]
      exact add_pos_of_pos_of_nonneg pos (sum_nonneg fun s _ => spent s)
    rw [show g.seed.eval f = 0 from ite_eq_right notSeed, zero_add] at supplied
    exact supplied
  refine (card_le_card sub).trans ((card_insert_le ..).trans ?_)
  rw [add_comm 1]
  apply Nat.add_le_add_right
  refine (card_bind (μ := FMeasure.count (range t)) (ν := fun s => g.arrivals (D s) i)
    (n := d * g.R) ?_).trans_eq (by simp)
  intro s hs
  simp only [FMeasure.supp_count, mem_range] at hs
  refine (card_bind (μ := (D s).toFMeasure) (fun a _ => g.sparse a i)).trans ?_
  exact Nat.mul_le_mul_right _ (h s (hs.trans_le ht))

/-- Time-wise tests on presentations to ensure a given inventory integral. -/
theorem due (t : ℕ) (i) (f : g.C → ℝ)
    : ∃ F : ℕ → g.Row → ℝ, ∀ D : ℕ → g.Plan,
      (∀ s, s < t → (D s).eval (F s) = (g.dense s).eval (F s))
        → (g.float D t i).eval f = (g.x t i).eval f := by
  induction t generalizing f with
  | zero => exact ⟨0, fun _ _ => by rw [float, x]⟩
  | succ t ih =>
    obtain ⟨F, h⟩ := ih (fun c => (1 - g.q t i c) * f c)
    refine ⟨fun s => if s = t then (fun a => (g.challenge a i).eval f) else F s, fun D hD => ?_⟩
    rw [float, x]
    change _ = (g.rise _ _ _ _).eval f
    rw [eval_rise, eval_rise]
    refine congrArg₂ (· + ·) (h D (fun s hs => ?_)) ?_
    · simpa only [ite_eq_right hs.ne] using hD s (by omega)
    · have := hD t (by omega)
      simp at this
      exact this
