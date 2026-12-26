/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.LensProjection
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth


namespace HitSide

/-- Lipschitz depth of a hit. -/
@[trop_unfold] abbrev depth (n : HitSide) (L H : Slot) (p : HPrime) : ℝˢ :=
  hitDepth (n.low L H p) (n.high L H p) p

end HitSide

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z : Station)

/-- Common target of the two projections at the hit. -/
@[legal_def 2] abbrev lensObj (n : HitSide) (L H : Slot) (p : HPrime) :=
  z.Lens (n.low L H p) (n.high L H p) p

@[legal_def 2] abbrev lensLow (n : HitSide) (L H : Slot) (p : HPrime) :
    z.Y L p .canon ⟶ₕ z.lensObj n L H p :=
  z.loOn (n.low L H p) (n.high L H p) L p

@[legal_def 2] abbrev lensHigh (n : HitSide) (L H : Slot) (p : HPrime) :
    z.Y H p .canon ⟶ₕ z.lensObj n L H p :=
  z.hiOn (n.low L H p) (n.high L H p) H p


/-- Projection of low reduction. -/
@[legal_def 2] abbrev lensLowAt (n : HitSide) (L H : Slot) (p : HPrime)
    (U : (z.X L).Sub) : (z.lensObj n L H p).Sub :=
  (z.lensLow n L H p).image (z.paint L p .canon U)

/-- Projection of high reduction. -/
@[legal_def 2] abbrev lensHighAt (n : HitSide) (L H : Slot) (p : HPrime)
    (U : (z.X H).Sub) : (z.lensObj n L H p).Sub :=
  (z.lensHigh n L H p).image (z.paint H p .canon U)

namespace LensCross
variable {z} {n : HitSide} {L H : Slot} {S : HFinset hPrimes} {p : HPrime}
variable (lc : z.LensCross n L H S)
include lc

theorem lowProjection (hp : p ∈ S) :
    z.LowProjection (n.low L H p) (n.high L H p) p 1
      (z.radY L p .canon) (z.lensLow n L H p) :=
  z.lowProjection (lc.pairing hp) lc.low (n.low_sub ..)

theorem highProjection (hp : p ∈ S) :
    z.HighProjection (n.low L H p) (n.high L H p) p 1
      (z.radY H p .canon) (z.powY H p .canon) (z.lensHigh n L H p) :=
  z.highProjection (lc.pairing hp) lc.high (n.high_sub ..)

theorem dim_lensObj (hp : p ∈ S) : (z.lensObj n L H p).dim = z.G.res (n.dim L H p) :=
  z.dim_Lens (lc.pairing hp)

end LensCross
end Station
end OAI.NumberTheory.RankCircuits.Square
