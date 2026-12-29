/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Moments.SubGaussian

/-! Centered Gaussian variables, in particular passing from marginal laws on a positive
cone to laws on differences by analytic continuation of MGFs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M.Gauss

open ProbabilityTheory MeasureTheory Real Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

/-- Centered Gaussian scalar. -/
structure Centered (P : Measure Ω) (X : Ω → ℝ) : Prop where
  gaussian : HasGaussianLaw X P
  mean : ∫ ω, X ω ∂P = 0

lemma Centered.law (h : Centered P X) :
    HasLaw X (gaussianReal 0 Var[X; P].toNNReal) P where
  aemeasurable := h.gaussian.aemeasurable
  map_eq := by rw [h.gaussian.map_eq_gaussianReal, h.mean]

lemma Centered.of_law {v : NNReal} (h : HasLaw X (gaussianReal 0 v) P) :
    Centered P X where
  gaussian := h.hasGaussianLaw
  mean := h.integral_eq.trans integral_id_gaussianReal

lemma Centered.congr (h : Centered P X) (e : X =ᵐ[P] Y) :
    Centered P Y where
  gaussian := h.gaussian.congr e
  mean := (integral_congr_ae e.symm).trans h.mean

lemma Centered.mgf_eq (h : Centered P X) (t : ℝ) :
    mgf X P t = exp (Var[X; P] * t ^ 2 / 2) := by
  simp [mgf_gaussianReal h.law, coe_toNNReal _ (variance_nonneg ..)]

lemma Centered.exp_int (h : Centered P X) (t : ℝ) :
    Integrable (fun ω => exp (t * X ω)) P :=
  h.law.integrable_comp (integrable_exp_mul_gaussianReal t)

/-- Any upper bound on the variance is a sub-Gaussian parameter. -/
lemma Centered.subgaussian (h : Centered P X) {v : ℝ} (hv : Var[X; P] ≤ v) :
    HasSubgaussianMGF X v.toNNReal P where
  integrable_exp_mul := h.exp_int
  mgf_le t := by
    rw [h.mgf_eq, coe_toNNReal _ ((variance_nonneg ..).trans hv)]
    gcongr

lemma map_eq_mgf [IsProbabilityMeasure P] {Λ : Type*} [MeasurableSpace Λ]
    {Q : Measure Λ} [IsFiniteMeasure Q] {Z : Λ → ℝ}
    (xm : AEMeasurable X P) (zm : AEMeasurable Z Q)
    (xp : ∀ t, 0 < mgf X P t) (h : ∀ t, mgf X P t = mgf Z Q t) :
    P.map X = Q.map Z := by
  apply Measure.ext_of_complexMGF_eq xm zm
  funext z
  apply eqOn_complexMGF_of_mgf (funext h)
  have hu : integrableExpSet X P = univ := eq_univ_of_forall fun t => mgf_pos_iff.mp (xp t)
  simp [hu]

lemma Centered.of_mgf [IsProbabilityMeasure P] (hm : AEMeasurable X P)
    {v : ℝ} (hv : 0 ≤ v) (h : ∀ t, mgf X P t = exp (v * t ^ 2 / 2)) :
    Centered P X := by
  refine .of_law (v := v.toNNReal) ⟨hm, ?_⟩
  refine Eq.trans (map_eq_mgf hm aemeasurable_id (fun t => h t ▸ exp_pos _) fun t => ?_)
    Measure.map_id
  change mgf X P t = mgf (fun x => x) (gaussianReal 0 v.toNNReal) t
  rw [h, mgf_fun_id_gaussianReal]
  simp [coe_toNNReal _ hv]

lemma tilted_mgf (P : Measure Ω) (X Y : Ω → ℝ) (t v : ℝ) :
    mgf Y (P.tilted fun ω => t * X ω) v =
      mgf (t • X + v • Y) P 1 / mgf X P t := by
  rw [mgf, integral_tilted_mul_eq_mgf]
  simp only [mgf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, exp_add,
    div_mul_eq_mul_div, integral_div]

/-- Analytic in s: use MGF analyticity for Y under tilt by tX. -/
private lemma mgf_on_line (hx : Centered P X) (hy : Centered P Y) (t : ℝ) :
    AnalyticOnNhd ℝ (fun s : ℝ => mgf (X + s • Y) P t) univ := by
  have := hx.gaussian.isProbabilityMeasure
  let Q := P.tilted fun ω => t * X ω
  -- Under the tilt we need exponential integrability of tX + vY.
  -- This sum is sub-Gaussian even when X and Y are dependent.
  have hu : integrableExpSet Y Q = univ := by
    refine eq_univ_of_forall fun v => ?_
    apply (integrable_tilted_iff (hx.exp_int t) (fun ω => exp (v * Y ω))).mpr
    have sum := ((hx.subgaussian le_rfl).const_mul t).add ((hy.subgaussian le_rfl).const_mul v)
    simpa only [one_mul, exp_add, smul_eq_mul] using sum.integrable_exp_mul 1
  -- Factor t out of tX + (ts)Y to recover the MGF along the line.
  have e (s : ℝ) : mgf (X + s • Y) P t = mgf Y Q (t * s) * mgf X P t := by
    rw [tilted_mgf, mul_smul, ← smul_add, mgf_smul_left, mul_one,
      div_mul_cancel₀ _ (mgf_pos (hx.exp_int t)).ne']
  simp_rw [e]
  intro s _
  apply AnalyticAt.mul _ analyticAt_const
  exact (analyticAt_mgf (X := Y) (μ := Q) (by rw [hu, interior_univ]; trivial)).comp
    (analyticAt_const.mul analyticAt_id)

/-- Gaussian on difference via Gaussian on cone. -/
lemma Centered.sub_of_add (hx : Centered P X) (hy : Centered P Y)
    (h : ∀ s : ℝ, 0 ≤ s → Centered P (X + s • Y)) :
    Centered P (X - Y) := by
  have := hx.gaussian.isProbabilityMeasure
  refine .of_mgf (hx.gaussian.aemeasurable.sub hy.gaussian.aemeasurable)
    (variance_nonneg (X - Y) P) ?_
  intro t
  have g : AnalyticOnNhd ℝ (fun s : ℝ => exp (Var[X + s • Y; P] * t ^ 2 / 2)) univ := by
    simp_rw [fun s : ℝ =>
      variance_add hx.gaussian.memLp_two (hy.gaussian.memLp_two.const_smul s),
      covariance_smul_right, variance_smul]
    intro s _
    fun_prop
  have ev : ∀ᶠ s : ℝ in nhds 1, mgf (X + s • Y) P t = exp (Var[X + s • Y; P] * t ^ 2 / 2) := by
    filter_upwards [le_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs using (h s hs).mgf_eq t
  simpa only [neg_one_smul, sub_eq_add_neg] using
    (mgf_on_line hx hy t).eqOn_of_preconnected_of_eventuallyEq g isPreconnected_univ
      (mem_univ 1) ev (mem_univ (-1))

end OAI.NumberTheory.HeckeWeil.M.Gauss
