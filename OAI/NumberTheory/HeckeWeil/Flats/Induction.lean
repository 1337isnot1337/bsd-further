/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.FeedbackAPI
public import OAI.NumberTheory.HeckeWeil.Flats.Goal

/-!
Inductive assembly of Euclidean flats (adapting ROB).
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Euc

theorem step [Press.FeedbackAPI] [SpeedAPI] [DiagonalAPI] [BarrierAPI]
    (k : ℕ) (hk : 1 ≤ k) (flat : Flat k) : Flat (k + 1) := by
  by_contra no
  have h := Press.FeedbackAPI.feedback k hk no
  have s := SpeedAPI.speed k hk no
  have d := DiagonalAPI.diagonal k hk
  have b := BarrierAPI.barrier k hk flat
  obtain ⟨c, _, ⟨⟨feed, speed⟩, diag⟩, barrier⟩ :=
    (((h.and s).and d).and b).exists_scale hk
  exact barrier (diag feed speed)

/-- Dimension one suffices since the box construction works for every positive dimension. -/
theorem inductionAPI [Press.FeedbackAPI] [SpeedAPI] [DiagonalAPI] [BarrierAPI]
    (line : Flat 1) : API := by
  constructor
  intro k
  change Flat k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨p, h⟩ := line
    exact ⟨p.pull (fun _ => 0), by funext x y; rw [Price.d_pull, h]; simp [EuclideanSpace.dist_eq]⟩
  induction k, hk using Nat.le_induction with
  | base => exact line
  | succ k hk ih => exact step k hk ih

end OAI.NumberTheory.HeckeWeil.Flats
