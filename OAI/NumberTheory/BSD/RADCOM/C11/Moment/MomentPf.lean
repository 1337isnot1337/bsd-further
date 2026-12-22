/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.CToE
public import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Proof
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.PassagePf
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Closure
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.ProbePf
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber.Moment
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Add
import OAI.NumberTheory.BSD.RADCOM.C11.Score.PowerLemmas
import OAI.NumberTheory.BSD.RADCOM.C05.EI.Cross

/-!
# Assemble the moment comparison
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Moment
open Sheet Energy Filter MeasureTheory

namespace Moment
variable {B : Blocks} {v : Dims B} {C D : Sheet}

private theorem Stage.Valid.symm [C.Length] [C.Complete] {s : Stage C v} (h : s.Valid)
    : s.e.IsSymm := by
  have := (h.raw_ei s.W.oneCol).symm
  change ((Nat.card Unit : ℝ) • s.e).IsSymm at this
  simpa using this

private theorem Corridor.Valid.symm
    [UPTheory] [C.Length] [C.Complete]
    {u : Ultrafilter ℕ} [D.Length]
    {F : (UP u (fun _ => C)).Map D} [F.PP]
    {r : Corridor F v} (h : r.Valid)
    : r.e.IsSymm := fun _ _ =>
  tendsto_nhds_unique_of_eventuallyEq
    (Euler.tendsto_apply h.e_lim tendsto_const_nhds tendsto_const_nhds)
    (Euler.tendsto_apply h.e_lim tendsto_const_nhds tendsto_const_nhds)
    (.of_forall fun i => (h.stage i).symm _ _)

end Moment

/-- For each word, a valid corridor and its trial passages give the moment bound.
The album construction uses these bounds and the grade laws to build the frames. -/
public theorem cToE [Spectrum.Theorem] [Album.CylinderTheorem] [Album.ThinTheorem]
    [CostBound] [Chart.FreeTheory] [GradedEI.{1}] [Deg.MatrixLimitService.{0}]
    [Label.ColumnShift.API] [C11EC.IncidenceFacts] [C11EC.PathFacts] : CToE where
  exists_frames hu hs hw hl _ _ _ hq _ ha hb _ _ _ _ card := by
    choose labels tagged corr shear using
      Spectrum.Theorem.exists_label hw.cen hw.unc.toLaw hl.coupled hq.rich
    refine Album.assemble ha hb hw.cen hq.rich (j := ⟨labels⟩) ⟨corr, tagged, fun I => ?_⟩ card
    intro _ _ _
    let J := labels I
    have ht := tagged I
    have hc := corr I
    have hshear := shear I
    have := FreeUl.of_nat hu
    have hr := corridor_valid I hu hs hw
    have hlaw : MeasurePreserving Prod.snd J.law J.snd.law :=
      ⟨measurable_snd, (Label.law_map J measurable_snd).symm⟩
    have hg := hl.coupled.grade.gradeLaw.piSum I
    rw [← Label.law_power, ← ht] at hg
    have grade := hg.comp hlaw
    refine ⟨?_, hc.mass, grade⟩
    intro ε hε
    refine Chamber.claim grade ?_ ?_ hr.symm ?_ ?_
    · let a : PairChannel I := (Channel.ofInt ε, 0)
      have hm := (hc.theta ones fstDir ⟨1, 0, by simp⟩ (FreeAbelianGroup.of a)).integrable
      simpa [a, zipChannel] using! hm
    · exact hc.mass.mono fun x hx => hx.nonneg _ _
    · refine (integral_from_law hlaw (hg.integrable_q _)).trans ?_ |>.symm
      dsimp only [J]
      rw [ht]
      simpa only [GVal.g, Prod.fst_sum, id_eq] using! hl.euler I
    · intro pos
      filter_upwards [exists_passage hw hl hq ht hshear hr ε hε pos]
        with n hn
      intro T htT hT
      obtain ⟨_, hp⟩ := hn htT hT
      exact hr.outcome htT hp

end OAI.NumberTheory.BSD.RADCOM.C11
