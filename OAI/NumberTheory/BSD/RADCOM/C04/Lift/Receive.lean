/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LitReady
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Second
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CostLim
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Place
public import OAI.NumberTheory.BSD.RADCOM.C02.Productive
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Stage
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import OAI.NumberTheory.HeckeWeil.G.Refraction
public import OAI.NumberTheory.ShaFiniteness.Flags.Interval

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

/--
For a family of arithmetic registers: one system receiving limits
of all restrictions with adequate top cost.
-/
structure Receives
    (W : Coh) [W.Coords]
    {ι : Type} (U : Ultrafilter ι)
    {K : ι → NF} (B : ∀ i, Arith.{1} (Tape.weight (K i)))
    (Λ : ι → ℝ)
    : Prop where
  receiver
    (C : ∀ i, (B i).L) (rank : ∀ᶠ i in U, 0 < len (C i))
    (ε : ι → ℝ)
    (hε : Tendsto ε U (𝓝 0)) (height : ∀ᶠ i in U, (B i).ht (C i) ≤ ↑(ε i * Λ i * len (C i) : ℝ))
    {R : Type 1} [RankLat R]
    (d : RankCone U (fun i => Set.Iic (C i)) R (fun i => (len (C i))⁻¹))
    (hd : Function.Surjective d.lim)
    : ∃ r : Receiver W (d.relax fun i => (B i).restrictedCost (Λ i) (C i)),
      r.InTune (d.delta fun i => (B i).restrictedDelta (Λ i) (C i))

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
