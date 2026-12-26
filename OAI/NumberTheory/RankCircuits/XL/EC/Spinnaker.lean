/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.EC.Beacon
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ledge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open Reef Gal
open Nat (Primes)

def Clear (p : Primes) (E : WeierstrassCurve ℚ) : Prop := ∃ V : GRep p, Realizes E V ∧ V.Adequate

abbrev p3 : Primes := ⟨3, by decide⟩
abbrev p5 : Primes := ⟨5, by decide⟩

end OAI.NumberTheory.RankCircuits.XL.EC
