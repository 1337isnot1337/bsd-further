/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF

/--
The index for the coefficient in the fixed-ratio bound.
We use a grid containing `g` whose relative cell size is at most the
given relative depth (when the latter is positive).
-/
def level {E : Curve} (g : E.dyadic) (x : ℝ) : ℕ :=
  Classical.epsilon fun n => 0 < n ∧ g.1 ∈ E.grid (2 ^ n) ∧ (0 < x → 1 ≤ x * (2 ^ n) ^ 2)

/-- Coefficient in the fixed-ratio bound. -/
def coeff {E : Curve} (g : E.dyadic) (x : ℝ) : ℝ := level g x * (2 ^ level g x) ^ 2

theorem coeff_nonneg {E : Curve} (g : E.dyadic) (x : ℝ) : 0 ≤ coeff g x := by
  unfold coeff
  positivity

end OAI.NumberTheory.BSD.RADCOM.PacketRF
