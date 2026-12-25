/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Receive
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.TwistPlace

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift

open OAI.NumberTheory.HeckeWeil AR G
open scoped ENNReal

section
variable {K : NF} (B : Arith.{1} (Tape.weight K)) (Λ : ℝ)

/-- Cost for the component receiver, before restriction or any length scaling. -/
def rxCost (x : B.L) : ℝ≥0∞ := ENNReal.ofReal Λ⁻¹ * B.eht x

/-- Reception condition in one system with coordinates. -/
def ReceivesHere {W : Coh} (L : W.Lit K) : Prop :=
  ∃ r : Receiver W (rxCost B Λ), ∀ (p : Nat.Primes) (F : NF) (s : Sector F (some p)),
    F ≤ K → r.Matches (L.sectorPlace s) (fun t x y => B.delta p F s (Λ * t) x y / Λ)
end

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
