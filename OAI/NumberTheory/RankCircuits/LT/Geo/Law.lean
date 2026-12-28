/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Matches
public import OAI.NumberTheory.RankCircuits.LT.Kernel.GroundFloor
public import OAI.NumberTheory.RankCircuits.LT.Amp.GL
public import OAI.NumberTheory.RankCircuits.LT.Amp.Smooth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo

open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- Exclude every ratio from E itself. -/
def Escapes (p : Ade E × Ade E) : Prop := ∀ x : E, x ≠ 0 → p.1 ^ 2 ≠ Ade.diag (x + x⁻¹ + 2) * p.2

end OAI.NumberTheory.RankCircuits.LT.Geo
