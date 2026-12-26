/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Hum
public import OAI.NumberTheory.RankCircuits.XL.Seed.Density

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter Topology

namespace Hum
variable {K : Type} [Field K] [NumberField K] (χ : Hum K)

lemma tint_mem (J) : χ.tint J ∈ χ.tones := by
  induction J using D.induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | neg _ a => rw [map_neg]; exact neg_mem a
  | atom v => rw [atom]; exact ping_tone χ v

def palette : D K →+ χ.tones :=
  χ.tint.codRestrict _ χ.tint_mem

lemma palette_val (J) : (χ.palette J).val = χ.tint J := rfl

end Hum

end OAI.NumberTheory.RankCircuits.XL.Seed
