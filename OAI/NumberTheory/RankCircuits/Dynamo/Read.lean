/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Sequential

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

@[trop_unfold] def smallCap := Q 10000

@[internal] def smallClamp (x : ℝˢ) := max (-smallCap) (min x smallCap)

/-- A globally legal version of ρ. Used on small numbers
(far within the cutoff). -/
@[legal_def 0] def readout (x : ℝˢ) := topS.res' (smallClamp x) (by unfold smallClamp; trop)

@[trop_trigger readout] theorem readout_eq {x} (m : |x| ≤ smallCap) :
    readout x = ρ x := by
  rw [readout,Scale.res',smallClamp,min_eq_left (by trop),max_eq_right (by trop)]

@[legal_def 0, trop_unfold] abbrev rn (i : ℕˢ) := readout i

end OAI.NumberTheory.RankCircuits.Dynamo
