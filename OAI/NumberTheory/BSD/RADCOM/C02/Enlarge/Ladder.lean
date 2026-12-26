/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Result
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Drop.Grow
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Garden
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Harvest
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plot.Bound
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Optimal

public section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil.G C02

/-- Every ready family of meters can be enlarged. -/
theorem Ready.enlarge
    {F : Frame} [Copies F] [Full F] {S : Signals F}
    {τ : Type} {α : τ → Type} [∀ t, Fintype (α t)] {σ : Type 1} [Nonempty σ]
    {D₀ : ℕ → ℕ} {req : τ → Sep.Request} {r : σ → Meter S τ}
    {pt : ∀ a, Paint (r a).W α}
    (h : Ready D₀ req r pt) : Nonempty (Result D₀ r pt) := by
  obtain ⟨k, hs, hr⟩ := exists_fixed h
  obtain ⟨p⟩ := exists_plant h hs
  obtain ⟨g, hf, hseed⟩ := exists_grove k p.D p.seed p.fixed p.capped
  obtain ⟨s, recipes⟩ := exists_gray h.center h.tight h.win g
  exact nonempty_result h hr p g hf hseed s recipes

end OAI.NumberTheory.BSD.RADCOM.Enlarge
