/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Stage
public import OAI.NumberTheory.BSD.RADCOM.C11.Installer
public import OAI.NumberTheory.BSD.RADCOM.C11.World.GuardService
public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Stage
public import OAI.NumberTheory.BSD.RADCOM.C11.BToC
public import OAI.NumberTheory.BSD.RADCOM.C11.CToE
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareTheory
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Provide

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Diag Filter

theorem stage
    [Installer] [GuardService.{1}] [AtoB] [BToC] [GradeStepTheorem] [OpStepTheorem] [CToE]
    [BareTheory.{1}] [Coh.ChartTheory] [Chart.FreeTheory] [TensorPressureTheory]
    : Stage where
  realize
      _ {_}
      hG
      {_ _ _} _ _ _ _ _ _ {_} _
      hs
      {u} _ {_}
      δ
      _ _ {_ _} _ {_} _ _
      r
      {a β}
      ha hb
      {_}
      hA hg := by
    have hu := FreeUl.le_atTop u
    obtain ⟨S, s, P, _, hv, hst, hg', hp⟩ := AtoB.produce hu (r.worldGuard_valid β) (hA.mono hu) hg
    obtain ⟨hu', D, _, _, _, _, M, N, ν, R, r', _, _, hr, _, _, hf⟩ := Installer.install r u
    refine ⟨_, _, hu', D, inferInstance, inferInstance, N, inferInstance, inferInstance, r', ?_⟩
    obtain ⟨w, hw, m, hm, hpad⟩ := BToC.exists_step hG hs hu hr hf hv hst hg'
    obtain ⟨l, hl⟩ := GradeStepTheorem.exists_label hu hv hw
    obtain ⟨A, p, Q, hq⟩ := OpStepTheorem.exists_op hu hv hw hp hl
    have : NeZero (4 * a) := ⟨by omega⟩
    obtain ⟨e, he⟩ := CToE.exists_frames hu hv hw hl hq ha hb (Fintype.card_fin (4 * a))
    have := outDescent_const δ N
    obtain ⟨p, hp⟩ := hpad
    exact Ferry.calibration hw.cen hm hp hq.rich he

end OAI.NumberTheory.BSD.RADCOM.C11
