/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Flight
public import OAI.NumberTheory.RankCircuits.LT.Base.Good
public import OAI.NumberTheory.RankCircuits.LT.Base.Transfer

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local
open XL Seed North

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L]

/-- At a good prime every unit is the norm of a unit. -/
theorem exists_unit_norm (t : Flight K L)
    {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (good : Good L p) (x : v.F) (hx : ‖x‖ = 1) :
    ∃ y : w.F, t.NSpot h y = x ∧ ‖y‖ = 1 :=
  units_norm t h (fun y => by simpa only [Spot.norm_p] using good.norm_zpow _ y.ne_zero) x hx
