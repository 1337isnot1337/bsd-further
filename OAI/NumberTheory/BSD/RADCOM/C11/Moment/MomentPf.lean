/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Expected
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Main
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Step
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

namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet Energy Filter MeasureTheory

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

open C11EC in
/-- The moment comparison for a single word. -/
public theorem expected
    [CostBound] [Chart.FreeTheory] [GradedEI.{1}] [Deg.MatrixLimitService.{0}]
    [Label.ColumnShift.API] [IncidenceFacts] [PathFacts]
    [UPTheory]
    {u : Ultrafilter ℕ} {C D : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.PureRects]
    [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB] [D.Ab] [D.Tensor]
    [D.Rectangle] [D.Biexact] [D.PureRects] [D.Length] [D.ProductLength] [D.Complete] [D.Linear KB]
    [D.Compatible KB] [D.Linear ℂ] [D.Compatible ℂ] [D.Tower KB ℂ]
    {F : (UP u (fun _ => C)).Map D}
    [F.Total] [F.PP] [F.Sym] [F.IsEquiv] [F.LengthPreserving] [F.Linear KB]
    {β : Beta} {S : Finset TBin} [Nonempty S]
    {s : ℕ → Sample C β} {w : Step F β} {L : Label w.l.tgt.End GVal}
    (hu : (u : Filter ℕ) ≤ Filter.atTop) (hs : Sample.ValidSeq u S s) (hw : w.Valid s)
    (hl : GradeStep S s w L)
    {A p Q} (hq : OpStep S s w L A p Q)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {J : Label (w.l.tgt.word I).End (SVal I)} (ht : Spectrum.Tagged L J)
    (hc : Spectrum.Correct Q w.cen J) (hshear : Spectrum.Sheared Q w.unc J)
    : Spectrum.Expected β J.law := by
  intro ε hε
  have : FreeUl u := .of_nat hu
  have hr := corridor_valid I hu hs hw
  have hlaw : MeasurePreserving Prod.snd J.law (L.power I).law :=
    ⟨measurable_snd, by rw [← ht, Label.snd, Label.law_map _ measurable_snd]⟩
  have hg : GradeLaw (Fintype.card I * (β : ℝ)⁻¹) (L.power I).law (fun x => ∑ i, x i) := by
    rw [Label.law_power]
    exact hl.coupled.grade.gradeLaw.piSum I
  refine Chamber.claim (hg.comp hlaw) ?_ ?_ hr.symm ?_ ?_
  · let a : PairChannel I := (Channel.ofInt ε, 0)
    have hm := (hc.theta ones fstDir ⟨1, 0, by simp⟩ (FreeAbelianGroup.of a)).integrable
    simpa [a, zipChannel] using! hm
  · exact hc.mass.mono fun x hx => hx.nonneg _ _
  · refine (integral_from_law hlaw (hg.integrable_q β)).trans ?_ |>.symm
    simpa only [GVal.g, Prod.fst_sum] using! hl.euler I
  · intro pos
    filter_upwards [exists_passage hw hl hq ht hshear hr ε hε pos] with n hn
    intro T htT hT
    obtain ⟨_, hp⟩ := hn htT hT
    exact hr.outcome htT hp

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
