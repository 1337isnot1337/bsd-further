/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Subway
public import OAI.NumberTheory.RankCircuits.Tunnel.Deck
public import OAI.NumberTheory.RankCircuits.VF.Region

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Igneous Square HX
open VF Tunnel ScaleSeq HX.Obj

section

namespace VF.Region
variable {z : Archive} {a : Flank}

def bar (r : Region z a) : Bar (z.stageView r.slot) (z.Pool r.s) :=
  ⟨r.send,r.expense,by legal⟩

@[legal] theorem legal_bar : Legal (bar (z:=z) (a:=a)) := by unfold bar; legal

theorem bar_charge (r : Region z a) (X) : r.bar.charge X = r.charge X :=
  (r.charge_eq X).symm

end VF.Region

end

end OAI.NumberTheory.RankCircuits
