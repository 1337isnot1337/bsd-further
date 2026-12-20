/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Therm
public import OAI.NumberTheory.HeckeWeil.Prism.PL.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Full Bose measure (`q = 0`)

Direct proofs of the five `q = 0` properties of `bose 0` used by `Prism.Root`
and `Prism.Wire`, without the capped-spectrum machinery.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open MeasureTheory Filter Topology Real Set T OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

/-- The full Bose radial density is nonnegative everywhere. -/
lemma beta_nonneg_zero (r : ℝ) : 0 ≤ beta 0 r := by
  rw [beta_unlimited, fullBeta]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hs : sinh (r / 2) < 0 := sinh_neg_iff.mpr (by linarith)
    refine div_nonneg (cosh_pos _).le ?_
    have : 0 ≤ r * sinh (r / 2) ^ 3 := by
      rw [show r * sinh (r / 2) ^ 3 = (r * sinh (r / 2)) * sinh (r / 2) ^ 2 by ring]
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hr.le hs.le) (sq_nonneg _)
    nlinarith [pi_pos]
  · simp
  · have hs : 0 < sinh (r / 2) := sinh_pos_iff.mpr (by linarith)
    exact div_nonneg (cosh_pos _).le (by positivity)

@[fun_prop]
lemma measurable_betaSite_zero : Measurable (betaSite 0) := by
  unfold betaSite
  simp only [beta_unlimited, fullBeta]
  fun_prop

lemma volume_site :
    (volume : Measure Site) =
      Measure.map (fun z : ℝ × Plane => WithLp.toLp 2 z) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (WithLp.volume_preserving_toLp _ _).map_eq.symm

lemma partition_full {a : ℝ} (ha : 0 < a) :
    partition 0 a = (1 - exp (-a))⁻¹ := by
  unfold partition
  let e : {n : ℕ // Occ 0 n} ≃ ℕ :=
    Equiv.subtypeUnivEquiv fun _ => Or.inl rfl
  have he : (∑' n : {n // Occ 0 n}, exp (-a * n.val)) = ∑' n : ℕ, exp (-a * (n : ℝ)) :=
    e.tsum_eq (fun n : ℕ => exp (-a * (n : ℝ)))
  rw [he]
  rw [show (fun n : ℕ => exp (-a * (n : ℝ))) = (fun n : ℕ => exp (-a) ^ n) by
    ext n; rw [← exp_nat_mul]; congr 1; ring]
  exact tsum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos ha))

private lemma fullBeta_tail {a : ℝ} (ha : 0 < a) :
    ∃ C, 0 ≤ C ∧ ∀ r, a ≤ r → fullBeta r * (1 + r) ^ 5 ≤ C := by
  let C₁ : ℝ := 243 / (2 * π)
  let C₂ : ℝ := 243 * cosh 1 / (8 * π * a * (a / 2) ^ 3)
  refine ⟨max C₁ C₂, le_trans (by positivity) (le_max_left _ _), fun r hr => ?_⟩
  rcases le_or_gt r 2 with h2 | h2
  · refine le_trans ?_ (le_max_right C₁ C₂)
    set x : ℝ := r / 2 with hx_def
    have hx_lo : a / 2 ≤ x := by linarith
    have hx_hi : x ≤ 1 := by linarith
    have hs : a / 2 ≤ sinh x := hx_lo.trans (self_le_sinh_iff.mpr (by linarith))
    have hc : cosh x ≤ cosh 1 := by
      rw [cosh_eq, cosh_eq]
      have h1 : 0 ≤ exp 1 - exp x := sub_nonneg.mpr (exp_le_exp.mpr hx_hi)
      have h2' : 0 ≤ 1 - exp (-(1 + x)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
      have he1 : exp 1 * exp (-(1 + x)) = exp (-x) := by rw [← exp_add]; congr 1; ring
      have he2 : exp x * exp (-(1 + x)) = exp (-1) := by rw [← exp_add]; congr 1; ring
      nlinarith [mul_nonneg h1 h2']
    have hp : (1 + r) ^ 5 ≤ 243 := by
      have : 1 + r ≤ 3 := by linarith
      exact (pow_le_pow_left₀ (by linarith) this 5).trans_eq (by norm_num)
    rw [fullBeta]
    have hden : 8 * π * a * (a / 2) ^ 3 ≤ 8 * π * r * sinh x ^ 3 := by
      have h1 : (a / 2) ^ 3 ≤ sinh x ^ 3 := pow_le_pow_left₀ (by linarith) hs 3
      have h2' : 8 * π * a ≤ 8 * π * r := mul_le_mul_of_nonneg_left hr (by positivity)
      exact mul_le_mul h2' h1 (by positivity) (by nlinarith [pi_pos])
    calc
      cosh x / (8 * π * r * sinh x ^ 3) * (1 + r) ^ 5
          ≤ cosh 1 / (8 * π * a * (a / 2) ^ 3) * 243 := by
            have hpos1 : 0 < 8 * π * a * (a / 2) ^ 3 := by positivity
            have hdiv : cosh x / (8 * π * r * sinh x ^ 3) ≤
                cosh 1 / (8 * π * a * (a / 2) ^ 3) :=
              div_le_div₀ (cosh_pos 1).le hc hpos1 hden
            exact mul_le_mul hdiv hp (pow_nonneg (by linarith) 5) (div_nonneg (cosh_pos 1).le hpos1.le)
      _ = C₂ := by ring
  · refine le_trans ?_ (le_max_left C₁ C₂)
    set x : ℝ := r / 2 with hx_def
    have hx : 1 ≤ x := by linarith
    have h_sinh_pos : 0 < sinh x := sinh_pos_iff.mpr (by linarith)
    have h_sinh_ge : x ^ 2 / 2 ≤ sinh x := by
      have hy : 0 ≤ x / 2 := by linarith
      have t : x / 2 ≤ sinh (x / 2) := self_le_sinh_iff.mpr hy
      have e : sinh x = 2 * sinh (x / 2) * cosh (x / 2) := by
        simpa [show 2 * (x / 2) = x by ring] using sinh_two_mul (x / 2)
      rw [e]
      nlinarith [(sinh_lt_cosh (x / 2)).le]
    have h_cosh_le : cosh x ≤ 2 * sinh x := by
      have hx_le : 1 ≤ sinh x := hx.trans (self_le_sinh_iff.mpr (by linarith))
      nlinarith [cosh_sq_sub_sinh_sq x]
    have hp : (1 + r) ^ 5 ≤ 243 * x ^ 5 := by
      have : 1 + r ≤ 3 * x := by linarith
      exact (pow_le_pow_left₀ (by linarith) this 5).trans_eq (by ring)
    have hden : 2 * π * x ^ 5 ≤ 8 * π * x * sinh x ^ 2 := by
      have hsq : x ^ 4 / 4 ≤ sinh x ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h_sinh_ge 2
        nlinarith
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 8 * π * x)
      linarith
    have hfb : fullBeta r ≤ 1 / (2 * π * x ^ 5) := by
      rw [fullBeta, show r / 2 = x from rfl, show r = 2 * x by linarith]
      calc
        cosh x / (8 * π * (2 * x) * sinh x ^ 3)
            ≤ (2 * sinh x) / (8 * π * (2 * x) * sinh x ^ 3) := by gcongr
        _ = 1 / (8 * π * x * sinh x ^ 2) := by field_simp
        _ ≤ 1 / (2 * π * x ^ 5) := one_div_le_one_div_of_le (by positivity) hden
    calc
      fullBeta r * (1 + r) ^ 5 ≤ (1 / (2 * π * x ^ 5)) * (243 * x ^ 5) :=
        mul_le_mul hfb hp (by positivity) (by positivity)
      _ = C₁ := by
        dsimp [C₁]
        have hx0 : x ≠ 0 := by linarith
        field_simp

private lemma dim_site : Module.finrank ℝ Site = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]
  simp [Plane]

private lemma integrable_bracket {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {k : ℕ} (h : Module.finrank ℝ V < k) (C : ℝ) :
    Integrable (fun x : V => C / (1 + ‖x‖) ^ k) := by
  have i := integrable_one_add_norm (μ := (volume : Measure V))
    (show (Module.finrank ℝ V : ℝ) < k by exact_mod_cast h)
  simpa [div_eq_mul_inv, Real.rpow_neg (add_nonneg zero_le_one (norm_nonneg _))] using i.const_mul C

lemma bose_PL0_zero {f : PL Site} (hz : f =ᶠ[𝓝 0] 0) : Integrable f (bose 0) := by
  obtain ⟨r, hr, hzr⟩ := Metric.eventually_nhds_iff.mp hz
  obtain ⟨K, hK⟩ := f.exists_lipschitz
  have hf0 : f 0 = 0 := hz.self_of_nhds
  obtain ⟨C, hC, htail⟩ := fullBeta_tail hr
  rw [bose, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine (integrable_bracket (V := Site) (k := 4) (by rw [dim_site]; decide)
    (C * (K : ℝ))).mono' ?_ ?_
  · have : Measurable (fun x : Site => (ENNReal.ofReal (betaSite 0 x)).toReal • f x) := by
      refine (ENNReal.measurable_toReal.comp measurable_betaSite_zero.ennreal_ofReal).mul
        f.continuous.measurable
    exact this.aestronglyMeasurable
  · refine .of_forall fun x => ?_
    rw [smul_eq_mul, betaSite, ENNReal.toReal_ofReal (beta_nonneg_zero _), beta_unlimited,
      norm_mul, Real.norm_of_nonneg (by simpa using beta_nonneg_zero ‖x‖),
      Real.norm_eq_abs, le_div_iff₀ (by positivity)]
    by_cases hx : ‖x‖ < r
    · have : f x = 0 := hzr (by simpa [dist_zero_right] using hx)
      rw [this, abs_zero, mul_zero, zero_mul]
      positivity
    · have hfx : |f x| ≤ (K : ℝ) * (1 + ‖x‖) := by
        have h := hK.dist_le_mul x 0
        rw [Real.dist_eq, dist_zero_right, hf0, sub_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg)
      have hb : 0 ≤ fullBeta ‖x‖ := by simpa using beta_nonneg_zero ‖x‖
      have ht := htail ‖x‖ (le_of_not_gt hx)
      calc
        fullBeta ‖x‖ * |f x| * (1 + ‖x‖) ^ 4
            ≤ fullBeta ‖x‖ * ((K : ℝ) * (1 + ‖x‖)) * (1 + ‖x‖) ^ 4 := by gcongr
        _ = (fullBeta ‖x‖ * (1 + ‖x‖) ^ 5) * (K : ℝ) := by ring
        _ ≤ C * (K : ℝ) := mul_le_mul_of_nonneg_right ht K.coe_nonneg

/-- Direct specialization of `bose_PL0_zero` (kept for minimal diff in callers). -/
lemma PL.integrable_bose (f : PL Site) (hz : ∀ᶠ p in 𝓝 0, f p = 0) :
    Integrable f (bose 0) :=
  bose_PL0_zero hz

/-! ### Full Bose hinge integral -/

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
  have hs : sinh (x / 2) ≠ 0 := (sinh_pos_iff.mpr (by linarith)).ne'
  convert! ((hasDerivAt_exp_neg x).div
    ((hasDerivAt_one_sub_exp_neg x).fun_pow 2) (pow_ne_zero 2 hq)).fun_neg using 1
  dsimp [fullBeta]
  rw [sinh_eq, cosh_eq]
  have he : exp (-x) = exp (-(x / 2)) * exp (-(x / 2)) := by
    rw [← exp_add]; congr 1; ring
  have h1 : exp (x / 2) * exp (-(x / 2)) = 1 := by
    rw [← exp_add]; simp
  have hpos : exp (x / 2) ≠ 0 := (exp_pos _).ne'
  have hneg : exp (-(x / 2)) ≠ 0 := (exp_pos _).ne'
  have hsub : exp (x / 2) - exp (-(x / 2)) ≠ 0 := by
    have : 0 < sinh (x / 2) := sinh_pos_iff.mpr (by linarith)
    rw [sinh_eq] at this
    linarith
  field_simp [hq, hsub, hpos, hneg]
  rw [he]
  have hmul : exp (x / 2) = (exp (-(x / 2)))⁻¹ :=
    eq_inv_of_mul_eq_one_left h1
  rw [hmul]
  field_simp [hneg]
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
    ∫⁻ z : Plane, ENNReal.ofReal (betaSite 0 (WithLp.toLp 2 (a, z))) =
      ENNReal.ofReal (sliceMass a) := by
  set g : Plane → ℝ := fun z => betaSite 0 (WithLp.toLp 2 (a, z))
  have hg_nonneg : ∀ z, 0 ≤ g z := fun z => beta_nonneg_zero _
  have hg_meas : Measurable g :=
    measurable_betaSite_zero.comp (show Continuous (fun z : Plane => WithLp.toLp 2 (a, z)) by
      fun_prop).measurable
  obtain ⟨C, _, htail⟩ := fullBeta_tail ha
  have hg_int : Integrable g volume := by
    refine (integrable_bracket (V := Plane) (k := 5) (by simp [Plane]) C).mono'
      hg_meas.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hg_nonneg z), le_div_iff₀ (by positivity)]
    have hnorm : ‖WithLp.toLp 2 (a, z)‖ = √(a ^ 2 + ‖z‖ ^ 2) := by
      simp [WithLp.prod_norm_eq_of_L2]
    have hge_a : a ≤ √(a ^ 2 + ‖z‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hge_z : ‖z‖ ≤ √(a ^ 2 + ‖z‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have hfb : 0 ≤ fullBeta √(a ^ 2 + ‖z‖ ^ 2) := by
      simpa using beta_nonneg_zero √(a ^ 2 + ‖z‖ ^ 2)
    change beta 0 ‖WithLp.toLp 2 (a, z)‖ * (1 + ‖z‖) ^ 5 ≤ C
    rw [beta_unlimited, hnorm]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) 5) hfb).trans (htail _ hge_a)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall hg_nonneg)]
  congr 1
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
    have hfb : 0 ≤ fullBeta √(a ^ 2 + x ^ 2) := by
      simpa using beta_nonneg_zero √(a ^ 2 + x ^ 2)
    positivity

private def pole : Site := WithLp.toLp 2 (1, 0)

private lemma norm_pole : ‖pole‖ = 1 := by simp [pole]

private lemma inner_pole (x : Site) : ⟪pole, x⟫ = x.ofLp.1 := by
  simp [WithLp.prod_inner_apply, pole]

private lemma bose_radial {e : Site → Site} (m : MeasurePreserving e volume volume)
    (n : ∀ x, ‖e x‖ = ‖x‖) : MeasurePreserving e (bose 0) (bose 0) := by
  refine ⟨m.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply m.measurable hA, bose, withDensity_apply _ hA,
    withDensity_apply _ (hA.preimage m.measurable)]
  have h := setLIntegral_map (μ := volume) hA measurable_betaSite_zero.ennreal_ofReal m.measurable
  simpa [m.map_eq, betaSite, n] using h.symm

private lemma pole_mass {a : ℝ} (ha : 0 < a) :
    bose 0 {x | a < ⟪pole, x⟫} = ENNReal.ofReal (meanFun a) := by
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
    bose 0 {x | a < ⟪u, x⟫} = ENNReal.ofReal (meanFun a) := by
  let e := (ℝ ∙ (u - pole))ᗮ.reflection
  have he : e u = pole := Submodule.reflection_sub (by rw [hu, norm_pole])
  have m := bose_radial e.measurePreserving e.norm_map
  have s : {x | a < ⟪u, x⟫} = e ⁻¹' {x | a < ⟪pole, x⟫} := by
    ext; simp only [mem_ofPred_eq, mem_preimage, ← he, e.inner_map_map]
  rw [s, m.measure_preimage (by measurability), pole_mass ha]

private lemma unit_hinge {u : Site} (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) :
    (∫⁻ x, ENNReal.ofReal (⟪u, x⟫ - a)⁺ ∂bose 0) = ENNReal.ofReal (logPart a) := by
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

lemma bose_hinge_zero (u : Site) {a : ℝ} (ha : 0 < a) :
    (∫ x, (⟪u, x⟫ - a)⁺ ∂bose 0) = ‖u‖ * log (partition 0 (a / ‖u‖)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [posPart_eq_zero.mpr (neg_nonpos.mpr ha.le)]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have hdiv : 0 < a / ‖u‖ := div_pos ha hn
  have hlog : log (partition 0 (a / ‖u‖)) = logPart (a / ‖u‖) := by
    rw [partition_full hdiv, log_inv, logPart]
  rw [hlog, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop),
    ← ENNReal.toReal_ofReal (mul_nonneg hn.le (logPart_nonneg hdiv)), ENNReal.ofReal_mul hn.le,
    ← unit_hinge h1 hdiv, ← lintegral_const_mul _ (by fun_prop)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul hn.le, real_inner_smul_left]
  simp only [posPart_def]
  rw [mul_max_of_nonneg _ _ hn.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hn.ne',
    mul_div_cancel₀ _ hn.ne']

end OAI.NumberTheory.HeckeWeil.Prism
