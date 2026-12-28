/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Cuts
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Shape

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

namespace Cones

/--
A bound on a pair: some cone involving that pair is propositionally
entailed by this event.
-/
def Event.Binds (e : Event) (i : ℕ) : Prop :=
  ∃ t : Test, i ∈ t.s ∧ Atom.cone t ∈ e.vars ∧ ∀ p : Atom → Prop, e.interpret p → p (.cone t)

end Cones

end OAI.NumberTheory.BSD.RADCOM
