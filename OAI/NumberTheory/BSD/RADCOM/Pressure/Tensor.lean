/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorReduce
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltPenalty
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Tensor pressure formula via slope convolution
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Coh

namespace Bundle
variable {W : Coh} {S A : W.C.Ob} {ι : Type*} [Fintype ι] {p : Pens ι W.G.Cut}
variable [W.Strict] [W.Metric] [W.TiltCompat] {X : W.G.Cut}

/-- Tensor pressure for a spectator on the left. -/
theorem cylinder_full_mul (hS : W.Bundle S) (hA : W.Bundle A) :
    W.PCylinder S A (S * A) ((W.η.ob S).full * ·) :=
  PSlopeAction.cylinder {
    spectator := hS
    source := hA
    target := hS.mul hA
    len_apply := fun hx => Cut.len_mul le_rfl hx
    slope_fin := TiltCompat.penalize_right hS hA
  }

/-- Tensor pressure for a spectator on the right. -/
theorem cylinder_mul_full (hA : W.Bundle A) (hS : W.Bundle S) :
    W.PCylinder S A (A * S) (· * (W.η.ob S).full) :=
  PSlopeAction.cylinder {
    spectator := hS
    source := hA
    target := hA.mul hS
    len_apply := fun hx => (Cut.len_mul hx le_rfl).trans (mul_comm ..)
    slope_fin := fun hp l => (TiltCompat.penalize_left hA hS hp l).trans (mul_comm ..)
  }

public theorem P_full_mul
    (hS : W.Bundle S) (hA : W.Bundle A) (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full)
    : W.PFormula S A (S * A) ((W.η.ob S).full * ·) p :=
  (cylinder_full_mul hS hA).formula hp hle

public theorem P_mul_full
    (hA : W.Bundle A) (hS : W.Bundle S) (hp : p.Nonneg) (hle : ∀ i, p.tgt i ≤ (W.η.ob A).full)
    : W.PFormula S A (A * S) (· * (W.η.ob S).full) p :=
  (cylinder_mul_full hA hS).formula hp hle

public theorem facts_full_mul (hS : W.Bundle S) (hA : W.Bundle A) (hx : X ≤ (W.η.ob A).full)
    : W.CylinderFacts S A (S * A) ((W.η.ob S).full * ·) X :=
  (cylinder_full_mul hS hA).facts hx

public theorem facts_mul_full (hA : W.Bundle A) (hS : W.Bundle S) (hx : X ≤ (W.η.ob A).full)
    : W.CylinderFacts S A (A * S) (· * (W.η.ob S).full) X :=
  (cylinder_mul_full hA hS).facts hx

end Bundle

end Coh

end OAI.NumberTheory.BSD.RADCOM
