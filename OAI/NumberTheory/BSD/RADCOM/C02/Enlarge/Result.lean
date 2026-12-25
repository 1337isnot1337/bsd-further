/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Ready
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Exhibit
public import OAI.NumberTheory.BSD.RADCOM.C02.RoomSep
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Defs

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil.G C02

variable {F : Frame} [Copies F] {S : Signals F} {τ : Type} {α : τ → Type} {σ : Type 1}

structure Result (D₀ : ℕ → ℕ) (r : σ → Meter S τ) (pt : ∀ a, Paint (r a).W α) where
  D : τ → Slots
  T : Signals (Exp.frame F D)
  rooms : σ → Room T
  expand : Expansion r rooms
  center (a) : TrivialCenter (rooms a).W
  windows (a) : (rooms a).W.Windows
  clear : Clear rooms
  sep : RoomSep D₀ rooms
  compares (Δ : (σ → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : TestDiff Δ → ComparesBoxes r pt Δ c → Compares rooms Δ c

end OAI.NumberTheory.BSD.RADCOM.Enlarge
