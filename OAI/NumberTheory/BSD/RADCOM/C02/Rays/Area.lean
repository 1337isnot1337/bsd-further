/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Positive
import OAI.NumberTheory.BSD.RADCOM.C02.Width.Metric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Area under the directed gaps: along shifts
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays

open Set MeasureTheory
open Tape PosLat

lemma tent_area (c : ℝ) :
    (∫ x in Ioi (0 : ℝ), (c - x)⁺) = c⁺ ^ 2 / 2 := by
  rcases le_total c 0 with hc|hc
  · rw [posPart_eq_zero.mpr hc, zero_pow (by decide), zero_div]
    refine setIntegral_eq_zero_of_forall_eq_zero (fun x hx => ?_)
    exact posPart_eq_zero.mpr (sub_nonpos.mpr (hc.trans (le_of_lt hx)))
  calc
    _ = ∫ x in Ioc (0 : ℝ) c, (c - x)⁺ := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_Ioi Ioc_subset_Ioi_self (fun x hx => ?_)
      refine posPart_eq_zero.mpr (sub_nonpos.mpr ?_)
      exact le_of_not_ge (fun h => hx.2 ⟨hx.1,h⟩)
    _ = ∫ x in Ioc (0 : ℝ) c, c - x :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx =>
        posPart_eq_self.mpr (sub_nonneg.mpr hx.2)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hc,
        intervalIntegral.integral_sub intervalIntegrable_const (by exact (continuous_id').intervalIntegrable ..),
        intervalIntegral.integral_const, integral_id, posPart_eq_self.mpr hc, smul_eq_mul]
      ring

lemma two_tent_area (m t u : ℝ) :
    2 * ((∫ v in Ioi (0:ℝ), m * (t-u-v)⁺) +
      ∫ v in Ioi (0:ℝ), m * (u-t-v)⁺) = m * (t-u)^2 := by
  rw [integral_const_mul, integral_const_mul, tent_area, tent_area]
  rcases le_total u t with h|h
  · rw [posPart_eq_self.mpr (sub_nonneg.mpr h), posPart_eq_zero.mpr (sub_nonpos.mpr h)]
    ring
  · rw [posPart_eq_self.mpr (sub_nonneg.mpr h), posPart_eq_zero.mpr (sub_nonpos.mpr h)]
    ring

variable {L : Type*} [PosLat L] [Laws L]

lemma d2_self (x : L) : d2 x x = 0 :=
  d2_same ⟨le_rfl, le_rfl⟩

lemma d2_shift (x : L) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    d2 (shift x t) (shift x u) = PosLat.rate L * (t-u)^2 := by
  rw [d2_movement x ht hu, mul_comm]

end OAI.NumberTheory.BSD.RADCOM.Rays
