/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.BakeProof
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Complete
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.PadProof
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Recover
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.RefineProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.ConditionProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Specialization
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts

/-! Wiring the calibration theorem. -/

namespace OAI.NumberTheory.BSD.RADCOM.C12
open CalBase Filter Topology Coh Diag

private theorem row_lim
    {G : QGroup} {ι κ : Type 1} (U : Ultrafilter ι) (H : Ultrafilter κ) (z : ZSeq G (κ × ι))
    : Tendsto (fun k => (row k z).lim U) H (𝓝 (z.lim (fubiniOn H (fun _ => U) Prod.mk))) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨t, ht, c, h⟩ := exists_mem_nhds_isClosed_subset hs
  filter_upwards [fubiniOn.eventually.mp ((z.tendsto _).eventually_mem ht)] with k hk
  exact h (c.mem_of_tendsto ((row k z).tendsto U) hk)

public theorem calibration
    [Pack.Theory.{1}] [TensorPressureTheory] [OuterTheorem.{1}] [CubeLaw] [BareTheory.{1}]
    [ChartTheory] [Pen.Laws] [FlatTheory.{1, 1, 1}]
    : Calibration := by
  constructor
  intro _ T _ _ _ ι κ U H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ M _ _ _ _ _ _ _ _ c _ ν
    hc
  obtain ⟨P, hP, hpre⟩ := hc.witnesses
  obtain ⟨l, hl, hw⟩ := exists_fineLabel hc.good hP
  obtain ⟨d, hd⟩ := exists_condition hc.good hc.linear hl
  obtain ⟨g, R, x, hg⟩ :=
    calibrate (fun _ => Z.s_ne_zero _) (by simp) hc.good hl hd hpre hw.wit
  have pad := CalBase.pad hc.good hP hl hw hd g
  obtain ⟨p, hp, hv⟩ :=
    specialize_at hd hg pad
      (s' := fun z : ZSeq G (κ × ι) => (z.lim (fubiniOn H (fun _ => U) Prod.mk)).s)
      (r := row (G := G)) (H := H)
      (fun z => Z.continuous_s.continuousAt.tendsto.comp (row_lim U H z))
      (fun _ => Z.s_ne_zero _)
  have usable := hp.usable T
  exact ⟨_, _, hp.stage T M, usable.horizontal ν hv, usable.vertical ν hv (Rig.flat_flatten ν _)⟩

end OAI.NumberTheory.BSD.RADCOM.C12
