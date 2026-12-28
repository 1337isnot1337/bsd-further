/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Panel
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Arrange

/-! Bounded comparison points. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Scene
open OAI.NumberTheory.HeckeWeil G AR QBox

variable {H : Hall} {E : Type}

def Valued [Fintype E] (s : Scene H E) : Prop := H.Realizes s.pt

namespace Valued
variable [Fintype E] {s : Scene H E} (v : s.Valued)
include v

lemma realizes : H.Realizes s.pt := v

lemma bounds (i : Slots) {x : QBox i E} {m : ℝ} (h : x.Range m) :
    anchor m ≤ s.pt i x ∧ s.pt i x ≤ 0 := by
  have hu := good_units i E
  rw [anchor, ← v.realizes.units i, ← v.realizes.shift i _ hu]
  exact ⟨v.realizes.mono (hu.shift _) h.good (spreads_iff_units.mp h.spreads),
    v.realizes.mono h.good hu h.dull.units⟩

lemma capped (i : Slots) {x : QBox i E} {m : ℝ} (h : x.Range m) :
    Capped (s.pt i x) := ⟨m, 0, by simpa using v.bounds i h⟩

lemma zero (i : Slots) {x : QBox i E} (h : x.Range 0) : s.pt i x = 0 := by
  obtain ⟨a,b⟩ := v.bounds i h
  exact le_antisymm b (by simpa using a)

end Valued

lemma Renders.valued [Fintype E] {s : Scene H E} {p : Panel E}
    (r : s.Renders p) : s.Valued := r.toRealizes

end OAI.NumberTheory.BSD.RADCOM.Sep.Scene
