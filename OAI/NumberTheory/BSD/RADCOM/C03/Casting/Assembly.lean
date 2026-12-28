/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Pattern
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Grading
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Glass
public import OAI.NumberTheory.BSD.RADCOM.C03.StageRef.Typed
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Fusion

namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02

/-- Construct a symbolic carpet on grades using exact models. -/
public theorem exists_pattern [RecognitionAPI.{1}]
    {P : Type} {ν : P → ℝ} (S : Stage ν) (h : S.Refined) :
    ∃ (U : Studio) (Q : Carpet U) (D : Drawing Q ν), Pattern S D := by
  obtain ⟨g⟩ := Grading.exists_grading S.F
  let c : Loom := {
    P := P
    ν := ν
    S := S
    g := g
    pol := ⟨has_glass h.windows.gen h.corner⟩
    loc v := ⟨has_glass (h.windows.loc v) (h.corner_loc v)⟩
    robust := h.robust
    trimmed := h.trimmed
  }
  exact ⟨c.studio, c.carpet, c.drawing, c.pattern⟩

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
