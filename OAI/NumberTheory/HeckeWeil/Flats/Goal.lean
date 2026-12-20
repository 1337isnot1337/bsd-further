/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.TripSpec
public import OAI.NumberTheory.HeckeWeil.Flats.Euc.Frame

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.Flats

open Euc (Flat)

-- Feedback goal: see Press.FeedbackAPI.

class SpeedAPI : Prop where
  speed (k : ℕ) : 1 ≤ k → ¬Flat (k + 1) → Scale.Large k Scale.Speed

class DiagonalAPI : Prop where
  diagonal (k : ℕ) : 1 ≤ k →
    Scale.Large k fun c => c.Feedback → c.Speed → c.Trip

class BarrierAPI : Prop where
  barrier (k : ℕ) : 1 ≤ k → Flat k → Scale.Large k fun c => ¬c.Trip

end OAI.NumberTheory.HeckeWeil.Flats
