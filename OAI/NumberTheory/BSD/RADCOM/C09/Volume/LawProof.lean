/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Link
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Focus
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Price
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Star
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Exhaust
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Wing
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Project
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.PairGrid
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.OptSplit
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Low

/-!
# Volume law assembly
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

open OAI.NumberTheory.HeckeWeil.AR Filter

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}

namespace Weaver.Link

lemma shrinkLaw (h : L.Link R S) : S.ShrinkLaw where
  raw_shrink B _ :=
    h.tendsto_raw (E := fun n => (B.shrink n).profile G) (F := B.profile G)
      (fun _ => Edges.profile_lsc _ _)
      (fun i j => (B i j).monotone_profile_shrink G)
      (fun i j => (B i j).tendsto_profile_shrink)
      tendsto_const_nhds

/-- From section geometry to all raw numerical inequalities. -/
public theorem laws
    [W.Scaled] [R.Law] [R.HasTapes] [S.Basic]
    (h : L.Link R S) : S.Laws := by
  have := h.shrinkLaw
  have := h.zip
  have := S.wing_layered h
  exact S.laws_raw h.twoRaw h.splitRaw h.doubleRaw h.threeRaw h.internalRaw

end Weaver.Link

end OAI.NumberTheory.BSD.RADCOM.C09
