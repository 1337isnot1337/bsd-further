/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canon.First
import Mathlib.MeasureTheory.Measure.Prod

/-! Identify the finite-distance component by Tonelli. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology OAI.NumberTheory.HeckeWeil.AR
  OAI.NumberTheory.HeckeWeil.AR.ELat
open scoped ENNReal

namespace OAI.NumberTheory.ShaFiniteness.FrameFlags

universe u
variable {L : Type u} [RankLat L]

namespace First

private theorem calls_zero (x : First L) {s : ℝ} (hs : 0 < s)
    : eCall x 0 s + eCall 0 x s = ∫⁻ t, if s < |t| then ENNReal.ofReal |tailLen x t| else 0 := by
  have h : eCall x 0 s = eGap (move 0 (-s)) x := by rw [eGap_move_left, neg_neg, eCall]
  rw [h, eCall, eGap_eq, eGap_eq,
    ← lintegral_add_left (measurable_gap (move (0 : First L) (-s)).anti x.anti).ennreal_ofReal]
  apply lintegral_congr_ae
  have hae : ∀ᵐ t ∂volume, t ≠ -s := by simp [ae_iff]
  filter_upwards [hae] with t ht
  rw [tail_abs, move_apply, move_apply, zero_apply, zero_apply, zero_apply]
  -- Outside the central window exactly one shifted step contributes.
  have out : s < |t| ↔ ¬ (-s ≤ t ∧ t ≤ s) := by rw [← abs_le, not_le]
  have left : t ≤ -s ↔ s < |t| ∧ t ≤ 0 := by rw [out]; grind
  have right : t ≤ s ↔ ¬ s < |t| ∨ t ≤ 0 := by rw [out]; grind
  simp only [sub_nonpos, left, right]
  by_cases far : s < |t| <;> by_cases neg : t ≤ 0 <;>
    simp [far, neg, gap_of_le le_top, gap_of_le bot_le, gap_of_ge le_top, gap_of_ge bot_le,
      dist_top, dist_bot]

theorem sq_zero (x : First L) : eD x 0 ^ 2 = 2 * ∫⁻ t, ENNReal.ofReal ‖|t| * tailLen x t‖ := by
  rw [sq_eD, eDsq]
  congr 1
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun _ h => calls_zero x h),
    lintegral_lintegral_swap]
  · refine lintegral_congr fun t => ?_
    rw [show (fun s => if s < |t| then ENNReal.ofReal |tailLen x t| else 0)
          = (Iio |t|).indicator (fun _ => ENNReal.ofReal |tailLen x t|) from by
        ext; simp [indicator],
      lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, Ioi_inter_Iio, setLIntegral_const, Real.volume_Ioo]
    rw [Real.norm_eq_abs, abs_mul, abs_abs, ENNReal.ofReal_mul (abs_nonneg _), sub_zero, mul_comm]
  · exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd.norm)
      (((measurable_tail x.anti).comp measurable_snd).norm.ennreal_ofReal)
      measurable_const).aemeasurable

theorem near_iff (x : First L) : eD x 0 < ⊤ ↔ IsFil x := by
  have hm := (measurable_id.norm.mul (measurable_tail x.anti))
  have hpow : eD x 0 < ⊤ ↔ eD x 0 ^ 2 < ⊤ := by simp [ENNReal.pow_lt_top_iff]
  have hfil : IsFil x ↔ Integrable (fun t => (1 + |t|) * tailLen x t) :=
    ⟨IsFil.tail, fun h => ⟨x.anti, x.left, h⟩⟩
  rw [hpow, sq_zero, two_mul, ENNReal.add_lt_top, and_self, ← hasFiniteIntegral_iff_norm, hfil]
  simp only [add_mul, one_mul, integrable_add_iff_integrable_right' x.int]
  exact ⟨fun h => ⟨hm.aestronglyMeasurable, h⟩, fun h => h.2⟩

end First
end OAI.NumberTheory.ShaFiniteness.FrameFlags
