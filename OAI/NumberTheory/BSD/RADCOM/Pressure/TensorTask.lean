/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.TiltDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.CapDefs

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet MeasureTheory

namespace Coh

/--
Tensor pressure formula for penalties on the `A` factor,
in product `B` with spectator `S`.
-/
structure PFormula
    (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut) {ι : Type*} [Fintype ι] (p : Pens ι W.G.Cut)
    : Prop where
  neutral (h : W.Neutral S) (t : ℝ) : (W.D B).P (p.map f) t = W.r S * (W.D A).P p t
  le (t u : ℝ) : (W.D B).P (p.map f) (t + u) ≤ W.r S * (W.D A).P p u + W.r A * (W.D S).H (-t)
  dev (t x : ℝ) : |(W.D B).P (p.map f) t - W.r S * (W.D A).P p (t + x)| ≤ W.r A * (W.slope S).dev x
  hard {X} (hx : X ≤ (W.η.ob A).full) (t : ℝ)
    : ((W.D B).restrict (· ≤ f X)).P (p.map f) t
      = ∫ z, ((W.D A).restrict (· ≤ X)).P p (t + z) ∂(W.slope S).μ
  hard_neutral (h : W.Neutral S) {X} (hx : X ≤ (W.η.ob A).full) (t : ℝ)
    : ((W.D B).restrict (· ≤ f X)).P (p.map f) t = W.r S * ((W.D A).restrict (· ≤ X)).P p t

/-- Properties following from tensor pressure. -/
structure CylinderFacts (W : Coh) (S A B : W.C.Ob) (f : W.G.Cut → W.G.Cut) (X : W.G.Cut)
    : Prop where
  pinCost (h : W.Neutral S) {t s : ℝ} (hts : 0 ≤ t + s)
    : (W.D B).pinCost (f X) t s = W.r S * (W.D A).pinCost X t s
  reg_iff (h : 0 < W.r S) : W.Reg B (f X) ↔ W.Reg A X
  cap (t : ℝ) : W.cap B (f X) t = ∫ z, W.cap A X (t + z) ∂(W.slope S).μ
  cap_neutral (h : W.Neutral S) (t : ℝ) : W.cap B (f X) t = W.r S * W.cap A X t

end Coh
end OAI.NumberTheory.BSD.RADCOM
