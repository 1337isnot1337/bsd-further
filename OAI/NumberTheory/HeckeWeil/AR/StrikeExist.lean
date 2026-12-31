/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Strike
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import OAI.NumberTheory.BSD.RADCOM.Darboux
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Existence of strike law

This construction adapts the supporting slopes of OpenAI Math result 387 (`BSD/H2/CallLaw`
and `BSD/P2/Calls`). At each strike, the open tail mass is the negated supporting slope.
Put-call parity fixes its total mass by determining the slope at minus infinity.
Secant bounds identify capped payoffs, then monotone convergence removes the cap.

This gives the `PricePair` construction theorem (`law`, `call`, `mean`, etc.).
Next, `Displ` applies this with `C` and `D` the calls in the two orientations in WBT.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

open Strike

/--
Increment formula for the price `C`, via spread payoffs (thus not needing
prior integrability of the coordinate).
-/
def Tracks (μ : Measure ℝ) (C : ℝ → ℝ) : Prop := ∀ s t : ℝ, s < t → C s - C t = ∫ x, spread s t x ∂μ

namespace Tracks

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {C D : ℝ → ℝ} {m s t : ℝ}

lemma reverse (h : Tracks μ C)
    (he : ∀ s, C s - D (-s) = m - μ.real univ * s) :
    Tracks (rev μ) D := by
  intro s t hst
  rw [integral_map measurable_neg.aemeasurable (spread_int ..).1]
  have e : (fun x => spread s t (-x)) = fun x => (t - s) - spread (-t) (-s) x := by
    ext x
    unfold spread
    grind
  rw [e, integral_sub (integrable_const _) (spread_int ..), integral_const,
    ← h _ _ (neg_lt_neg hst), smul_eq_mul]
  have hs := he (-s)
  have ht := he (-t)
  rw [neg_neg] at hs ht
  linarith

/-- Recover integrability of the payoff and exact price by monotone convergence. -/
lemma payoff (h : Tracks μ C) (ht : Tendsto C atTop (𝓝 0)) (s : ℝ) :
    Integrable (fun x => max (x - s) 0) μ ∧ strike μ s = C s := by
  have hc : 0 ≤ C s := by
    apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop s] with t hst
    rw [← sub_nonneg, h s t hst]
    exact integral_nonneg (spread_nonneg hst.le)
  have e : (∫⁻ x, ENNReal.ofReal (max (x - s) 0) ∂μ) = ENNReal.ofReal (C s) := by
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C s - C n))
        atTop (𝓝 (ENNReal.ofReal (C s))) := by
      simpa [Function.comp_def] using
        ENNReal.tendsto_ofReal ((ht.comp tendsto_natCast_atTop_atTop).const_sub (C s))
    refine tendsto_nhds_unique_of_eventuallyEq
      (lintegral_tendsto_of_tendsto_of_monotone
        (f := fun n x => ENNReal.ofReal (spread s n x))
        (fun n => (spread_int ..).aemeasurable.ennreal_ofReal)
        (.of_forall fun x i j hij => ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl
          (max_le_max (sub_le_sub_left (Nat.cast_le.mpr hij) x) le_rfl)))
        (.of_forall fun x => tendsto_const_nhds.congr' ?_)) hlim ?_
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)] with n hn
      rw [spread, max_eq_right (sub_nonpos.mpr hn), sub_zero]
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s)] with n hn
      rw [h _ _ hn, ofReal_integral_eq_lintegral_ofReal (spread_int ..)
        (.of_forall (spread_nonneg hn.le))]
  have hp : 0 ≤ᵐ[μ] fun x => max (x - s) 0 := .of_forall fun _ => le_max_right ..
  have hm : AEStronglyMeasurable (fun x => max (x - s) 0) μ := by fun_prop
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hp).mpr (e.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [strike, integral_eq_lintegral_of_nonneg_ae hp hm, e, ENNReal.toReal_ofReal hc]

/-- The secant bound forces V to decrease. Its two endpoint profiles cancel in the integral. -/
lemma unique {G V : ℝ → ℝ}
    (h : ∀ s t, s < t → |G s - G t| ≤ (V s - V t) * (t - s))
    (hst : s < t) :
    G s = G t := by
  have anti : AntitoneOn V (Icc s t) := by
    intro x _ y _ hxy
    rcases hxy.eq_or_lt with rfl | lt
    · exact le_rfl
    have nonneg := (abs_nonneg _).trans (h x y lt)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left nonneg (sub_pos.mpr lt))
  have compare (H : ℝ → ℝ) (le : ∀ x y, H x - H y ≤ |G x - G y|) : H s ≤ H t := by
    have bound := (BSD.RADCOM.Darboux.endpoint_iff (F := H) anti anti).mp (by
      intro x y _ hxy _
      rcases hxy.eq_or_lt with rfl | lt
      · simp
      rw [mul_comm]
      exact (le x y).trans (h x y lt)) s t le_rfl hst.le le_rfl
    simpa using bound
  apply le_antisymm (compare G fun _ _ => le_abs_self _)
  have rev := compare (fun x => -G x) (by
    intro x y
    rw [neg_sub_neg, ← neg_sub (G x) (G y)]
    exact neg_le_abs _)
  exact neg_le_neg_iff.mp rev

/-- By telescoping, matching secant bounds give identical increments. -/
lemma of_bounds (h : ∀ s t, s < t → (C s - C t) / (t - s) ∈
    Icc (μ.real (Ioi t)) (μ.real (Ioi s))) :
    Tracks μ C := by
  let G (s : ℝ) := C s - ∫ x, spread s 0 x ∂μ
  have sub (s t : ℝ) : G s - G t = (C s - C t) - ∫ x, spread s t x ∂μ := by
    rw [show spread s t = fun x => spread s 0 x - spread t 0 x from by
      ext; unfold spread; ring, integral_sub (spread_int ..) (spread_int ..)]
    unfold G
    ring
  intro s t hst
  rw [← sub_eq_zero, ← sub, sub_eq_zero]
  apply unique (V := fun s => μ.real (Ioi s)) _ hst
  intro a b hab
  rw [sub]
  have hp := sub_pos.mpr hab
  have hk := h a b hab
  rw [mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp] at hk
  obtain ⟨lo, hi⟩ := spread_bounds (μ := μ) hab.le
  have e : μ.real (Ioi b) * (b - a) ≤ μ.real (Ici b) * (b - a) :=
    mul_le_mul_of_nonneg_right (measureReal_mono Ioi_subset_Ici_self) hp.le
  rw [abs_le]
  constructor <;> linarith [hk.1, hk.2]

end Tracks

/--
A convex call curve and its reflected put determine a law of mass `R` and first moment `m`.
The zero limits and parity force both prices to be nonnegative and decreasing.
-/
structure PricePair (C D : ℝ → ℝ) (R m : ℝ) : Prop where
  parity (s : ℝ) : C s - D (-s) = m - R * s
  convex : ConvexOn ℝ univ C
  call_tail : Tendsto C atTop (𝓝 0)
  put_tail : Tendsto D atTop (𝓝 0)

namespace PricePair

/-- Passing to right limits preserves the supporting inequalities and gives the
right continuity needed to assign the mass at each atom. -/
private lemma supporting_slope {C : ℝ → ℝ} (hc : ConvexOn ℝ univ C) :
    ∃ F : StieltjesFunction ℝ, ∀ s t, (t - s) * F s ≤ C t - C s := by
  have hi (s : ℝ) : s ∈ interior (univ : Set ℝ) := by simp
  let g (s : ℝ) := derivWithin C (Ioi s) s
  have hm : Monotone g := fun x y h => hc.monotoneOn_rightDeriv (hi x) (hi y) h
  have support (s t) : (t - s) * g s ≤ C t - C s := by
    rcases lt_trichotomy s t with h | rfl | h
    · rw [← le_div_iff₀' (sub_pos.mpr h), ← slope_def_field]
      exact hc.rightDeriv_le_slope_of_mem_interior (hi s) trivial h
    · simp
    · have u := (hc.slope_le_leftDeriv_of_mem_interior trivial (hi s) h).trans
        (hc.leftDeriv_le_rightDeriv_of_mem_interior (hi s))
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at u
      unfold g
      linarith only [u]
  refine ⟨hm.stieltjesFunction, fun s t => ?_⟩
  have hs : Tendsto id (𝓝[>] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hC := (continuousOn_univ.mp (hc.continuousOn isOpen_univ)).tendsto s
  exact le_of_tendsto_of_tendsto' ((hs.const_sub t).mul (hm.tendsto_rightLim s))
    ((hC.comp hs).const_sub (C t)) (fun x => support x t)

/-- Adjacent unit secants squeeze every supporting slope at infinity. -/
private lemma slope_limit {C f : ℝ → ℝ} (ht : Tendsto C atTop (𝓝 0))
    (hf : ∀ s t, (t - s) * f s ≤ C t - C s) : Tendsto f atTop (𝓝 0) := by
  have step (a : ℝ) : Tendsto (fun x => C (x + a)) atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have lower := ht.sub (step (-1))
  have upper := (step 1).sub ht
  rw [sub_zero] at lower upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
    (fun x => by linarith only [hf x (x + -1)]) (fun x => by linarith only [hf x (x + 1)])

/-- The finite law of mass `R` reproducing the increments of `C`. -/
def law (C : ℝ → ℝ) (R : ℝ) : Measure ℝ :=
  (Classical.epsilon fun μ : FiniteMeasure ℝ =>
    (μ : Measure ℝ).real univ = R ∧ Tracks μ C).toMeasure

instance (C : ℝ → ℝ) (R : ℝ) : IsFiniteMeasure (law C R) := by
  unfold law
  infer_instance

variable {C D : ℝ → ℝ} {R m : ℝ} (h : PricePair C D R m)
include h

private lemma law_spec : (law C R).real univ = R ∧ Tracks (law C R) C := by
  obtain ⟨F, hF⟩ := supporting_slope h.convex
  have top : Tendsto F atTop (𝓝 0) := slope_limit h.call_tail hF
  -- Put-call parity reflects each supporting slope into one for the put.
  have put : Tendsto (fun s => -R - F (-s)) atTop (𝓝 0) := by
    apply slope_limit h.put_tail
    intro s t
    have a := h.parity (-s)
    have b := h.parity (-t)
    rw [neg_neg] at a b
    linarith only [hF (-s) (-t), a, b]
  have bot : Tendsto F atBot (𝓝 (-R)) := by
    simpa [Function.comp_def] using (put.const_sub (-R)).comp tendsto_neg_atBot_atTop
  have mass : F.measure univ = ENNReal.ofReal R := by
    rw [F.measure_univ bot top, zero_sub, neg_neg]
  have fin : IsFiniteMeasure F.measure := ⟨mass.trans_lt ENNReal.ofReal_lt_top⟩
  have nonpos (s) : F s ≤ 0 :=
    ge_of_tendsto top ((eventually_ge_atTop s).mono fun _ hs => F.mono hs)
  have tail (s) : F.measure.real (Ioi s) = -F s := by
    rw [Measure.real, F.measure_Ioi top, zero_sub,
      ENNReal.toReal_ofReal (neg_nonneg.mpr (nonpos s))]
  refine Classical.epsilon_spec (p := fun μ : FiniteMeasure ℝ =>
    (μ : Measure ℝ).real univ = R ∧ Tracks μ C) ⟨⟨F.measure, fin⟩, ?_, ?_⟩
  · change F.measure.real univ = R
    rw [Measure.real, mass, ENNReal.toReal_ofReal (neg_nonpos.mp (le_of_tendsto' bot nonpos))]
  · apply Tracks.of_bounds (μ := F.measure)
    intro s t hst
    rw [tail, tail, mem_Icc, le_div_iff₀ (sub_pos.mpr hst), div_le_iff₀ (sub_pos.mpr hst)]
    constructor <;> linarith only [hF s t, hF t s]

lemma mass : (law C R).real univ = R := h.law_spec.1

lemma tracks : Tracks (law C R) C := h.law_spec.2

lemma tracks_rev : Tracks (rev (law C R)) D :=
  h.tracks.reverse (by rw [h.mass]; exact h.parity)

lemma call (s : ℝ) : strike (law C R) s = C s :=
  (h.tracks.payoff h.call_tail s).2

lemma put (s : ℝ) : strike (rev (law C R)) s = D s :=
  (h.tracks_rev.payoff h.put_tail s).2

lemma int : Integrable (fun x => x) (law C R) := by
  have hp := (h.tracks.payoff h.call_tail 0).1
  have hn := (h.tracks_rev.payoff h.put_tail 0).1.comp_measurable measurable_neg
  apply (hp.sub hn).congr
  filter_upwards with x
  change max (x - 0) 0 - max (-x - 0) 0 = x
  grind

lemma mean : (∫ x, x ∂law C R) = m := by
  have e := Strike.put_call h.int 0
  rw [h.call, h.put, h.parity, mul_zero, mul_zero, sub_zero, sub_zero] at e
  exact e.symm

end OAI.NumberTheory.HeckeWeil.AR.PricePair
