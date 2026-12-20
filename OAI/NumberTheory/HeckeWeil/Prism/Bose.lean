/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.T.Generator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open MeasureTheory Filter Topology Real Set T OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

def tailFactor (z : ℝ) := (1 + z) / (1 - z) ^ 3

/-- Radial density in the three-dimensional Bose measure. -/
def fullBeta (r : ℝ) := exp (-r) * tailFactor (exp (-r)) / (2 * π * r)

def betaSite (x : Site) := fullBeta ‖x‖

def bose : Measure Site := volume.withDensity (fun x => ENNReal.ofReal (betaSite x))

private lemma fullBeta_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ fullBeta r := by
  have : 0 ≤ 1 - exp (-r) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  unfold fullBeta tailFactor
  positivity

lemma betaSite_nonneg (x : Site) : 0 ≤ betaSite x := fullBeta_nonneg (norm_nonneg _)

@[fun_prop] lemma measurable_betaSite : Measurable betaSite := by
  unfold betaSite fullBeta tailFactor
  fun_prop

lemma volume_site :
    (volume : Measure Site) =
      Measure.map (fun z : ℝ × Plane => WithLp.toLp 2 z) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_toLp _ _).map_eq.symm

private def sliceMass (x : ℝ) : ℝ := exp (-x) / (1 - exp (-x)) ^ 2

private def meanFun (x : ℝ) : ℝ := exp (-x) / (1 - exp (-x))

private def logPart (x : ℝ) : ℝ := -log (1 - exp (-x))

private lemma one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - exp (-x) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))

private lemma sliceMass_nonneg {x : ℝ} : 0 ≤ sliceMass x :=
  div_nonneg (exp_pos _).le (sq_nonneg _)

private lemma meanFun_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ meanFun x :=
  div_nonneg (exp_pos _).le (one_sub_exp_neg_pos hx).le

private lemma logPart_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ logPart x :=
  neg_nonneg.mpr (log_nonpos (one_sub_exp_neg_pos hx).le (by linarith [exp_pos (-x)]))

private lemma hasDerivAt_exp_neg (x : ℝ) : HasDerivAt (fun y => exp (-y)) (-exp (-x)) x := by
  simpa using (hasDerivAt_neg x).exp

private lemma hasDerivAt_one_sub_exp_neg (x : ℝ) :
    HasDerivAt (fun y => 1 - exp (-y)) (exp (-x)) x := by
  simpa using (hasDerivAt_exp_neg x).const_sub 1

private lemma hasDerivAt_sliceMass {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => -sliceMass y) (2 * π * x * fullBeta x) x := by
  have hq : 1 - exp (-x) ≠ 0 := (one_sub_exp_neg_pos hx).ne'
  convert! ((hasDerivAt_exp_neg x).div
    ((hasDerivAt_one_sub_exp_neg x).fun_pow 2) (pow_ne_zero 2 hq)).fun_neg using 1
  dsimp [fullBeta, tailFactor]
  field_simp [hq, hx.ne', pi_pos.ne']
  ring

private lemma hasDerivAt_meanFun {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => -meanFun y) (sliceMass x) x := by
  have hq : 1 - exp (-x) ≠ 0 := (one_sub_exp_neg_pos hx).ne'
  convert! ((hasDerivAt_exp_neg x).div (hasDerivAt_one_sub_exp_neg x) hq).fun_neg using 1
  dsimp [sliceMass]
  field_simp [hq]
  ring

private lemma hasDerivAt_logPart {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => -logPart y) (meanFun x) x := by
  have hq : 1 - exp (-x) ≠ 0 := (one_sub_exp_neg_pos hx).ne'
  change HasDerivAt (fun y => -(-log (1 - exp (-y)))) (exp (-x) / (1 - exp (-x))) x
  simp_rw [neg_neg]
  exact (hasDerivAt_one_sub_exp_neg x).log hq

private lemma tendsto_one_sub_exp_neg : Tendsto (fun x : ℝ => 1 - exp (-x)) atTop (𝓝 1) := by
  simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_sub 1

private lemma tendsto_sliceMass_atTop : Tendsto sliceMass atTop (𝓝 0) := by
  have h := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div
    (tendsto_one_sub_exp_neg.pow 2) (by norm_num)
  rw [zero_div] at h
  exact h.congr fun _ => rfl

private lemma tendsto_meanFun_atTop : Tendsto meanFun atTop (𝓝 0) := by
  have h := (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div
    tendsto_one_sub_exp_neg (by norm_num)
  rw [zero_div] at h
  exact h.congr fun _ => rfl

private lemma tendsto_logPart_atTop : Tendsto logPart atTop (𝓝 0) := by
  unfold logPart
  simpa using (tendsto_one_sub_exp_neg.log (by norm_num)).neg

private lemma ftc {a : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -f x) (g x) x)
    (hp : ∀ x ∈ Ioi a, 0 ≤ g x) (hl : Tendsto f atTop (𝓝 0)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g x) = ENNReal.ofReal (f a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hl.neg)
    ((ae_restrict_mem measurableSet_Ioi).mono hp),
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl.neg]
  simp

private lemma radial (f : ℝ → ℝ) :
    (∫ z : Plane, f ‖z‖) = ∫ x in Ioi 0, (2 * π) * (x * f x) := by
  have d : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have v : (volume : Measure Plane).real (Metric.ball 0 1) = π := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 1) d]
    simp [pi_pos.le]
  rw [integral_fun_norm_addHaar volume f, d, v, integral_const_mul]
  simp [smul_eq_mul, mul_assoc]

private lemma axis_lintegral {a : ℝ} (ha : 0 < a) :
    ∫⁻ z : Plane, ENNReal.ofReal (betaSite (WithLp.toLp 2 (a, z))) =
      ENNReal.ofReal (sliceMass a) := by
  set g : Plane → ℝ := fun z => betaSite (WithLp.toLp 2 (a, z))
  have hg : (∫ z, g z) = sliceMass a := by
    have hrad : ∀ z : Plane, g z = fullBeta √(a ^ 2 + ‖z‖ ^ 2) := fun z => by
      simp [g, betaSite, WithLp.prod_norm_eq_of_L2]
    simp_rw [hrad]
    rw [radial (fun x => fullBeta √(a ^ 2 + x ^ 2))]
    have hc : Continuous (fun x => -sliceMass √(a ^ 2 + x ^ 2)) := by
      refine Continuous.neg (Continuous.div (by fun_prop) (by fun_prop) ?_)
      intro x
      have : 0 < √(a ^ 2 + x ^ 2) := sqrt_pos_of_pos (by positivity)
      exact pow_ne_zero 2 (one_sub_exp_neg_pos this).ne'
    have ht : Tendsto (fun x : ℝ => √(a ^ 2 + x ^ 2)) atTop atTop :=
      tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide)))
    rw [integral_Ioi_of_hasDerivAt_of_nonneg hc.continuousWithinAt _ _
      (tendsto_sliceMass_atTop.comp ht).neg]
    · simp [sqrt_sq ha.le]
    · intro x (hx : 0 < x)
      have hr : 0 < a ^ 2 + x ^ 2 := by positivity
      convert! (hasDerivAt_sliceMass (sqrt_pos_of_pos hr)).comp x
        ((((hasDerivAt_id' x).fun_pow 2).const_add (a ^ 2)).sqrt hr.ne') using 1
      have hs : √(a ^ 2 + x ^ 2) ≠ 0 := (sqrt_pos_of_pos hr).ne'
      dsimp
      field_simp [hs]
    · intro x (hx : 0 < x)
      have hfb := fullBeta_nonneg (sqrt_nonneg (a ^ 2 + x ^ 2))
      positivity
  have hg_int : Integrable g volume := by
    by_contra h
    have hp : 0 < sliceMass a := div_pos (exp_pos _) (pow_pos (one_sub_exp_neg_pos ha) _)
    exact hp.ne' (hg.symm.trans (integral_undef h))
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun _ => betaSite_nonneg _), hg]

private def pole : Site := WithLp.toLp 2 (1, 0)

private lemma norm_pole : ‖pole‖ = 1 := by simp [pole]

private lemma inner_pole (x : Site) : ⟪pole, x⟫ = x.ofLp.1 := by
  simp [WithLp.prod_inner_apply, pole]

private lemma bose_radial {e : Site → Site} (m : MeasurePreserving e volume volume)
    (n : ∀ x, ‖e x‖ = ‖x‖) : MeasurePreserving e bose bose := by
  refine ⟨m.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply m.measurable hA, bose, withDensity_apply _ hA,
    withDensity_apply _ (hA.preimage m.measurable)]
  have h := setLIntegral_map (μ := volume) hA measurable_betaSite.ennreal_ofReal m.measurable
  simpa [m.map_eq, betaSite, n] using h.symm

private lemma pole_mass {a : ℝ} (ha : 0 < a) :
    bose {x | a < ⟪pole, x⟫} = ENNReal.ofReal (meanFun a) := by
  simp_rw [inner_pole]
  rw [bose, withDensity_apply _ (by measurability), volume_site,
    setLIntegral_map (by measurability) (by fun_prop) (by fun_prop)]
  have e : (fun z : ℝ × Plane => WithLp.toLp 2 z) ⁻¹' {x | a < x.ofLp.1} = Ioi a ×ˢ univ := by
    ext; simp
  have d : ∀ x ∈ Ici a, HasDerivAt (fun y => -meanFun y) (sliceMass x) x :=
    fun x hx => hasDerivAt_meanFun (ha.trans_le hx)
  rw [e, setLIntegral_prod _ (by fun_prop),
    ← ftc d (fun _ _ => sliceMass_nonneg) tendsto_meanFun_atTop]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : a < x) => ?_
  rw [Measure.restrict_univ]
  exact axis_lintegral (ha.trans hx)

private lemma mass {u : Site} (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) :
    bose {x | a < ⟪u, x⟫} = ENNReal.ofReal (meanFun a) := by
  let e := (ℝ ∙ (u - pole))ᗮ.reflection
  have he : e u = pole := Submodule.reflection_sub (by rw [hu, norm_pole])
  have m := bose_radial e.measurePreserving e.norm_map
  have s : {x | a < ⟪u, x⟫} = e ⁻¹' {x | a < ⟪pole, x⟫} := by
    ext; simp only [mem_ofPred_eq, mem_preimage, ← he, e.inner_map_map]
  rw [s, m.measure_preimage (by measurability), pole_mass ha]

private lemma unit_hinge {u : Site} (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) :
    (∫⁻ x, ENNReal.ofReal (⟪u, x⟫ - a)⁺ ∂bose) = ENNReal.ofReal (logPart a) := by
  rw [lintegral_eq_lintegral_meas_lt _
    (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop)]
  calc
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal (meanFun (x + a)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      simp only [posPart_def, lt_sup_iff, lt_sub_iff_add_lt, hx.not_gt, or_false]
      exact mass hu (by linarith)
    _ = _ := by
      rw [ftc (f := fun x => logPart (x + a)), zero_add]
      · intro x (hx : 0 ≤ x)
        simpa using (hasDerivAt_logPart (show 0 < x + a by linarith)).comp_add_const x a
      · exact fun x (hx : 0 < x) => meanFun_nonneg (by linarith)
      · exact tendsto_logPart_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)

lemma bose_hinge (u : Site) {a : ℝ} (ha : 0 < a) :
    (∫ x, (⟪u, x⟫ - a)⁺ ∂bose) = ‖u‖ * -log (1 - exp (-(a / ‖u‖))) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [posPart_eq_zero.mpr (neg_nonpos.mpr ha.le)]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hdiv : 0 < a / ‖u‖ := div_pos ha hn
  change _ = ‖u‖ * logPart (a / ‖u‖)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop),
    ← ENNReal.toReal_ofReal (mul_nonneg hn.le (logPart_nonneg hdiv)), ENNReal.ofReal_mul hn.le,
    ← unit_hinge h1 hdiv, ← lintegral_const_mul _ (by fun_prop)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul hn.le, real_inner_smul_left]
  simp only [posPart_def]
  rw [mul_max_of_nonneg _ _ hn.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hn.ne',
    mul_div_cancel₀ _ hn.ne']

lemma integrable_hinge (u : Site) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => (⟪u, x⟫ - a)⁺) bose := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [posPart_eq_zero.mpr (neg_nonpos.mpr ha.le)]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  by_contra h
  have e := integral_undef h
  rw [bose_hinge _ ha] at e
  exact (mul_pos hn (neg_pos.mpr (log_neg (one_sub_exp_neg_pos (div_pos ha hn))
    (sub_lt_self _ (exp_pos _))))).ne' e

end OAI.NumberTheory.HeckeWeil.Prism
