/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Head
public import OAI.NumberTheory.RankCircuits.LT.Base.Transfer

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] {S : Parcel}

lemma head_norm (t : Flight K L) :
    Tendsto t.NAU (head S) (head S) :=
  tendsto_head.mpr (fun r hr => by
    have cont : Continuous (t.NBU r) :=
      Units.continuous_map (B.continuous_normMap ..)
    have p (x) : Ade.getU r (t.NAU x) = t.NBU r (Ade.getU r x) :=
      Units.ext (Ade.normMap_apply ..)
    simp only [p]
    simpa only [map_one,Function.comp_def] using (cont.tendsto 1).comp (head_get hr))
