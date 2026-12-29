/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
import OAI.NumberTheory.HeckeWeil.AR.CutProof
import OAI.NumberTheory.HeckeWeil.AR.ScoreProof
import OAI.NumberTheory.ShaFiniteness.Flags.Canon.Moment
import OAI.NumberTheory.ShaFiniteness.Flags.Canon.Cone

noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR ELat

namespace OAI.NumberTheory.ShaFiniteness
namespace FrameFlags

universe u
variable {L : Type u} [RankLat L]

private theorem indicator (U : L)
    : IsFil (fun t =>
      if t ≤ 0 then
        ⊤
      else if t ≤ 1 then
        U
      else
        ⊥) := by
  refine isFil_bounded _ ?_ ?_ 0 1 (fun _ h => ite_eq_left h) ?_
  · intro s t h
    dsimp
    split_ifs <;> first | exact le_top | exact bot_le | grind
  · intro t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [First.eventually_le_iff_of_left t 0, First.eventually_le_iff_of_left t 1]
      with s hs ht
    simp [hs, ht]
  · intro t h
    simp [h.not_ge, (zero_lt_one.trans h).not_ge]

private def ofIsFil (f : ℝ → L) (h : IsFil f) : Space L :=
  ⟨⟨f, h.anti, h.left, First.of_isFil_int h⟩, (First.near_iff _).mpr h⟩

theorem has (L : Type u) [RankLat L] : Nonempty (HasFlags L) :=
  ⟨{
    X := Space L
    cut x := x.val
    ind U := ofIsFil _ (indicator U)
    reads := {
      isFil_cut x := (First.near_iff _).mp x.near
      exists_cut f h := ⟨ofIsFil f h, rfl⟩
      le_iff_cut := Part.le_iff_val
      len_eq_cut := Space.len_trace
      cut_zero t := by simp only [Part.val_zero, First.zero_apply]
      cut_shift x s t := by simp only [Part.val_shift, First.move_apply]
      cut_dil := Space.dil_apply
      cut_ind _ _ := rfl
    }
  }⟩

end FrameFlags

public instance : FlagTheory where
  has := FrameFlags.has

end OAI.NumberTheory.ShaFiniteness
