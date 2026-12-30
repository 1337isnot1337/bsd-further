/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Ultra
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Dup
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Pin
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Scale

/-!
# Stability of integral matrix graphs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Graph

open OAI.NumberTheory.HeckeWeil AR G

theorem stable [RescaleAPI.{1}] {P : Type} {ν : P → ℝ}
    (K : Type) [Field K] (v : P → K → ℝ) (active : P → Prop) :
    C02.Stable (ν := ν) (Has K v active) where
  trim := Has.trim
  reset := Has.reset
  dup h _ := h.dup
  focus := Has.focus
  scaled h c _ := h.scaled c
  ultra u _ _ h := has_ultra u h (fun _ hp => .of_forall fun _ => hp)

end OAI.NumberTheory.BSD.RADCOM.Graph
