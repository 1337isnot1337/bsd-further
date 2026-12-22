/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Service
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Frame
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.RetroTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Theory
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.MaskPEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Two
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Carry
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Price
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rates
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Signal
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Subset
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Realize

/-!
# Batch service via Kit laws
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Cones Eul Kit

variable [FrameLaw] [Coh.HJetAPI] [Coh.MarkerAPI] [SlotTheory] [LoomTheory]
  [CostTheory] [PacketRF.RetrofitTheory] [Pen.Laws] [GramTheory]
  [VMark.PECTheory] [VMark.TwoPair] [PhaseV.MaskTheory]

private theorem done
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
    {P : GoodSet} [W.RRegular P]
    (k : Kit T W P)
    : k.engine.Furnished k.K k.Y := by
  have short : k.engine.Short k.ready := ⟨oneRate, twoRate, fun M hM ℓ _ _ => k.price_bound M hM ℓ⟩
  have runs := short.rounds k.extern (fun _ _ h => Active.timed h) fun _ _ h => Active.panel h
  exact ⟨runs.laws k.extern k.natural, fun w _ _ _ _ hv hm ht _ hl h => k.signal w hv hm ht hl h⟩

public theorem batchService : BatchService where
  engine P _ K good Y hy tag := by
    let k : Kit _ _ P := ⟨K, good, Y, hy, tag⟩
    exact ⟨k.engine, done k⟩

end OAI.NumberTheory.BSD.RADCOM.Trials
