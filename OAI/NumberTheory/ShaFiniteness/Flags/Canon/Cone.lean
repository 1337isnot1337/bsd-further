/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canon.Full
public import OAI.NumberTheory.HeckeWeil.AR.ExtendedProof
import OAI.NumberTheory.HeckeWeil.AR.Rayed
import OAI.NumberTheory.HeckeWeil.AR.WBT
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cone on the finite-distance component

Scaling the score parameter scales both the strike and the call value,
so the squared distance scales quadratically. For a chord out of zero,
shift the cuts to level zero and use monotonicity of chords to bound
the rescaled flag by the chord point. Their lengths agree, giving equality.
Thus the rescalings of any fixed flag form a constant-speed ray.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology OAI.NumberTheory.HeckeWeil.AR
  OAI.NumberTheory.HeckeWeil.AR.ELat

namespace OAI.NumberTheory.ShaFiniteness.FrameFlags

universe u
variable {L : Type u} [RankLat L]

namespace First

variable {s : ℝ}

theorem rescaleInt (hs : 0 < s) (x : First L)
    : Integrable (tailLen (fun t => x (t / s)))
      ∧ (∫ t, tailLen (fun t => x (t / s)) t) = s * x.trace := by
  have e : tailLen (fun t => x (t / s)) = fun t => tailLen x (t / s) := by
    funext t
    simp [tailLen, div_le_iff₀ hs]
  rw [e]
  exact ⟨x.int.comp_div hs.ne', by rw [Measure.integral_comp_div, abs_of_pos hs, smul_eq_mul]; rfl⟩

def scale (hs : 0 < s) (x : First L) : First L where
  atLevel t := x (t / s)
  anti := fun _ _ h => x.anti (by gcongr)
  left t :=
    (x.left _).comp
      (f := fun u => u / s)
      (s := Iic t) (continuousWithinAt_id.div_const _)
      (fun u h => show u / s ≤ t / s from div_le_div_of_nonneg_right h hs.le)
  int := (rescaleInt hs x).1

theorem trace_scale (hs : 0 < s) (x : First L) : (scale hs x).trace = s * x.trace :=
  (rescaleInt hs x).2

theorem scale_zero (hs : 0 < s) : scale hs (0 : First L) = 0 := by
  ext t
  simp [scale, zero_apply, div_le_iff₀ hs]

private theorem eGap_trace (x y : First L)
    : eGap x y = ENNReal.ofReal (x.trace - (x ⊓ y).trace) := by
  rw [← eGap_inf]
  exact penalty_of_le inf_le_left

theorem eGap_scale (hs : 0 < s) (x y : First L)
    : eGap (scale hs x) (scale hs y) = ENNReal.ofReal s * eGap x y := by
  rw [eGap_trace, show scale hs x ⊓ scale hs y = scale hs (x ⊓ y) from rfl, trace_scale,
    trace_scale, ← mul_sub, ENNReal.ofReal_mul hs.le, eGap_trace]

theorem eCall_scale (hs : 0 < s) (x y : First L) (a : ℝ)
    : eCall (scale hs x) (scale hs y) (s * a) = ENNReal.ofReal s * eCall x y a := by
  have h : move (scale hs x) (s * a) = scale hs (move x a) := by
    ext t
    change x ((t - s * a) / s) = x (t / s - a)
    rw [sub_div, mul_div_cancel_left₀ _ hs.ne']
  rw [eCall, h, eGap_scale, eCall]

theorem eD_scale (hs : 0 < s) (x y : First L)
    : eD (scale hs x) (scale hs y) = ENNReal.ofReal s * eD x y := by
  -- Rescale the integration variable and the call values, one factor each.
  apply (ENNReal.pow_right_strictMono (by decide : 2 ≠ 0)).injective
  dsimp only
  rw [Raw.sq_scaled _ _ hs, mul_pow, Raw.sq_density, sq, mul_assoc,
    ← lintegral_const_mul _ (Raw.measurable_density ..)]
  congr 1
  refine lintegral_congr fun t => ?_
  rw [Raw.density, Raw.density, eCall_scale, eCall_scale, ← mul_add, mul_left_comm]

end First

abbrev Space (L : Type u) [RankLat L] := Part (0 : First L)

namespace Space

theorem len_trace (x : Space L) : len x = x.val.trace := by
  -- Component length is the difference of the two gaps to zero.
  change (eGap x.val 0).toReal - (eGap 0 x.val).toReal = _
  rw [← eGap_inf, ← eGap_inf (0 : First L), inf_comm (0 : First L),
    First.eGap_toReal inf_le_left, First.eGap_toReal inf_le_right, First.trace_zero]
  ring

variable {s t : ℝ}

def posScale (hs : 0 < s) (x : Space L) : Space L := ⟨
  First.scale hs x.val,
  by
    have h := First.eD_scale hs x.val 0
    rw [First.scale_zero] at h
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top x.near
⟩

theorem posScale_zero (hs : 0 < s) : posScale hs (0 : Space L) = 0 := by
  apply ELat.Part.ext
  simp [posScale, First.scale_zero]

theorem posScale_one (x : Space L) : posScale one_pos x = x := by
  ext u
  simp [posScale, First.scale]

theorem posScale_mul (hs : 0 < s) (ht : 0 < t) (x : Space L)
    : posScale (mul_pos hs ht) x = posScale hs (posScale ht x) := by
  ext u
  simp [posScale, First.scale, div_div]

theorem dist_posScale (hs : 0 < s) (x y : Space L)
    : dist (posScale hs x) (posScale hs y) = s * dist x y := by
  rw [dist_edist, ← Part.eD_val]
  change (eD (First.scale hs x.val) (First.scale hs y.val)).toReal = _
  rw [First.eD_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le, Part.eD_val, ← dist_edist]

open scoped unitInterval

theorem posScale_chord (r : I) (hr : 0 < (r : ℝ)) (x : Space L) : posScale hr x = chord 0 x r := by
  apply eq_of_len_eq
  · rw [Part.le_iff_val]
    intro t
    -- Shift the two cuts being compared to level zero.
    let y := shift x (-(t / r.val))
    have e : chord 0 y r = shift (chord 0 x r) (-t) := by
      simpa [y, mul_div_cancel₀ _ hr.ne'] using chord_shift 0 x 0 (-(t / r.val)) r
    have h : chord (0 ⊓ y) (0 ⊓ y) r ≤ chord 0 y r :=
      chord_mono inf_le_left inf_le_right r
    rw [chord_same, e, Part.le_iff_val] at h
    have h0 : (0 : First L) 0 ⊓ x.val (0 - -(t / r.val)) ≤
        (chord 0 x r).val (0 - -t) := h 0
    simp [First.zero_apply] at h0
    exact h0
  · rw [len_chord, len_zero, mul_zero, zero_add, len_trace, len_trace]
    exact First.trace_scale hr _

def expand (s : ℝ) (x : Space L) : Space L := if hs : 0 < s then posScale hs x else 0

theorem expand_mul (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Space L)
    : expand (s * t) x = expand s (expand t x) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [expand]
  rcases ht.eq_or_lt with rfl | ht
  · simp [expand, hs, posScale_zero]
  simp [expand, hs, ht, mul_pos hs ht, posScale_mul]

private theorem expand_isRay (x : Space L) : IsRay (fun t => expand t x) := by
  refine isRay_of_radial fun t ht s hs hst => ?_
  have h0 : expand 0 x = 0 := by simp [expand]
  rw [h0]
  rcases hs.eq_or_lt with rfl | hs
  · rw [fraction_nonpos le_rfl ht.le, chord_zero, h0]
  have hr : 0 < (fraction s t : ℝ) := (fraction_eq hs.le hst).symm ▸ div_pos hs ht
  have e : expand (fraction s t) (expand t x) = chord 0 (expand t x) (fraction s t) :=
    (dite_eq_left hr).trans (posScale_chord _ hr _)
  rw [← e, ← expand_mul hr.le ht.le, fraction_mul hs.le hst]

instance : BTCone (Space L) where
  toBT := inferInstance
  dil := expand
  dil_nonpos h _ := dite_eq_right h.not_gt
  dil_one x := by simp [expand, posScale_one]
  dil_mul := expand_mul
  dist_dil {t} ht x y := by
    rcases ht.eq_or_lt with rfl | ht
    · simp [expand]
    · simp [expand, ht, dist_posScale]
  dist_dil_self {t s} ht hs x := by
    simpa [expand, posScale_one, dist_origin_left] using expand_isRay x ht hs
  dil_mono t := by
    intro x y h
    by_cases ht : 0 < t
    · rw [expand, expand, dite_eq_left ht, dite_eq_left ht, Part.le_iff_val]
      exact fun u => Part.le_iff_val.mp h (u / t)
    · simp [expand, ht]

theorem dil_apply (hs : 0 < s) (x : Space L) (u : ℝ) : (dil s x).val u = x.val (u / s) := by
  change (expand s x).val u = _
  rw [expand, dite_eq_left hs]
  rfl

end Space
end OAI.NumberTheory.ShaFiniteness.FrameFlags
