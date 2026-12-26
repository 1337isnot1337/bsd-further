/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Signal

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sep.Fare

open OAI.NumberTheory.HeckeWeil T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Real
open scoped Classical

variable (f : Fare) (R : Type) [Fintype R]

def board (J : ℝ) : View Site (Bool × Bool × R × R) :=
  View.copies {cloud 1 0} (fun p => (p.1, p.2.2.1)) ⊔
  View.copies {cloud 1 f.z} (fun p => p.2.2.2) ⊔
  View.copies {hub J} (fun p => (p.2.1, if p.1 = p.2.1 then p.2.2.1 else p.2.2.2)) ⊔
  View.copies {hub J + cloud 1 f.z} (fun p => if p.1 = p.2.1 then p.2.2.2 else p.2.2.1)

def boardPrice (J : ℝ) (x y : Bool → ℝ) : WithBot ℝ :=
  f.price.score (f.board R J) (fun p => x p.1 + y p.2.1) (fun _ => 1)

def penalty (s : ℝ) (i : Bool) : ℝ := if i then -s else 0

def boardTail (r t : ℝ) := (r / 2 + 1) * exp ((2 * r - t) / (r / 2 + 1))

end OAI.NumberTheory.BSD.RADCOM.Sep.Fare
