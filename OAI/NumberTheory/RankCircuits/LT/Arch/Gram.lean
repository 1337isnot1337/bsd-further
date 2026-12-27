/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Fubini
public import OAI.NumberTheory.RankCircuits.LT.Amp.Mirror
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Holomorphicity from a holomorphic Gram kernel

For a full-support finite measure and jointly continuous, suitably bounded
`F x z`, holomorphicity of the Gram kernel in its second variable implies
holomorphicity of `F x` for *every* `x` (not just almost surely).

A functional that annihilates every kernel section takes a value on `F x` with zero
second moment, so it annihilates every sample. We apply this to the difference between the
two sides of Cauchy's integral formula.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Metric
open scoped ComplexConjugate Manifold Real
open UpperHalfPlane

namespace Arch

namespace Gram

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [WeaklyLocallyCompactSpace Y]
variable (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [WeaklyLocallyCompactSpace Y]
  [μ.IsOpenPosMeasure] in
lemma dominated {F : X → Y → ℂ} (cf : Continuous (Function.uncurry F))
    {B : Y → ℝ} (cB : Continuous B) (bd : ∀ x y, ‖F x y‖ ≤ B y) :
    Amp.Dominated μ fun (z : Y × Y) x => conj (F x z.1) * F x z.2 := by
  refine Amp.dominated_of_bound (by fun_prop) fun s hs => ?_
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn (f := fun z => B z.1 * B z.2) (by fun_prop)
  exact ⟨C, fun z hz x => (norm_mul_le_of_le (by simpa using bd x z.1) (bd x z.2)).trans
    ((le_abs_self _).trans (hC z hz))⟩

/-- A functional that kills every section of the Gram kernel kills every sample, because its
value on `F x` has second moment zero. -/
lemma vanish {F : X → Y → ℂ} (cf : Continuous (Function.uncurry F))
    {B : Y → ℝ} (cB : Continuous B) (bd : ∀ x y, ‖F x y‖ ≤ B y) (A : Amp Y)
    (h : ∀ y, A (fun t => ∫ x, conj (F x y) * F x t ∂μ) = 0) (x : X) : A (F x) = 0 := by
  have cx x : Continuous (F x) := cf.comp (.prodMk_right x)
  have d := dominated μ cf cB bd
  have sq x : A.mirror.prod A (fun z => conj (F x z.1) * F x z.2) = (‖A (F x)‖ ^ 2 : ℝ) := by
    have cc : Continuous fun y => conj (F x y) := Complex.continuous_conj.comp (cx x)
    rw [Amp.prod_apply_mul _ _ cc (cx x), Amp.mirror_apply _ cc]
    simp [Complex.conj_mul']
  obtain ⟨i, v⟩ := d.fubini (A.mirror.prod A)
  simp only [Amp.prod_apply _ _ d.continuous, h, Amp.eval_zero, sq, integral_complex_ofReal,
    eq_comm (a := (0 : ℂ)), Complex.ofReal_eq_zero] at i v
  have cA : Continuous fun x => A (F x) := A.continuous cf
  by_contra hx
  exact (integral_pos_of_integrable_nonneg_nonzero (cA.norm.pow 2) i.re
    (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).ne' v

omit [WeaklyLocallyCompactSpace Y] in
/-- Integration around a circle, transported to `Y` by `p` and weighted by `k`. -/
lemma circle_admissible {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {k : ℂ → ℂ} {p : ℂ → Y}
    (ck : ContinuousOn k (sphere c R)) (cp : ContinuousOn p (sphere c R)) :
    Amp.Admissible fun f : Y → ℂ => ∮ z in C(c, R), k z * f (p z) := by
  have ci {f : Y → ℂ} (hf : Continuous f) : CircleIntegrable (fun z => k z * f (p z)) c R :=
    (ck.mul (hf.comp_continuousOn cp)).circleIntegrable hR
  refine ⟨fun hf hg => ?_, fun a f _ => ?_, ?_⟩
  · simp only [mul_add]
    exact circleIntegral.integral_add (ci hf) (ci hg)
  · simp only [mul_left_comm _ a]
    exact circleIntegral.integral_const_mul ..
  · obtain ⟨D, hD⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn ck
    refine ⟨2 * π * R * |D|, p '' sphere c R, (isCompact_sphere c R).image_of_continuousOn cp,
      by positivity, fun {f} _ r hr b => ?_⟩
    rw [mul_assoc]
    exact circleIntegral.norm_integral_le_of_norm_le_const hR fun z hz =>
      norm_mul_le_of_le ((hD z hz).trans (le_abs_self D)) (b _ (mem_image_of_mem _ hz))

/-- If the Gram kernel is holomorphic in its second variable, then so is every sample. Cauchy's
formula holds for the kernel sections, so by `vanish` it holds for `F x`. -/
lemma holo {q : Y → ℍ} {s : ℍ → Y} (cs : Continuous s)
    (e : ∀ z, q (s z) = z)
    {F : X → Y → ℂ} (cf : Continuous (Function.uncurry F))
    {B : Y → ℝ} (cB : Continuous B) (bd : ∀ x y, ‖F x y‖ ≤ B y)
    (hg : ∀ y, ∃ g : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧
      ∀ t, (∫ x, conj (F x y) * F x t ∂μ) = g (q t)) (x : X) :
    ∃ g : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g ∧ ∀ y, F x y = g (q y) := by
  have cx : Continuous (F x) := cf.comp (.prodMk_right x)
  have path {c : ℂ} {R : ℝ} (hc : closedBall c R ⊆ {z | 0 < z.im}) :
      ContinuousOn (fun z => s (ofComplex z)) (sphere c R) := fun z hz =>
    (cs.continuousAt.comp (mdifferentiableAt_ofComplex
      (hc (sphere_subset_closedBall hz))).continuousAt).continuousWithinAt
  have cauchy {c : ℂ} {R : ℝ} (hR : 0 < R) (hc : closedBall c R ⊆ {z | 0 < z.im}) {y}
      (hy : (q y : ℂ) ∈ ball c R) :
      F x y = (2 * π * Complex.I)⁻¹ * ∮ z in C(c, R), (z - q y)⁻¹ * F x (s (ofComplex z)) := by
    have adm := circle_admissible hR.le (k := fun z => (z - q y)⁻¹)
      ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
        sub_ne_zero.mpr (ne_of_mem_of_not_mem hy (by simp [mem_sphere.mp hz])).symm) (path hc)
    have := vanish μ cf cB bd (.point y - (2 * π * Complex.I)⁻¹ • .build _ adm) (fun y' => by
      obtain ⟨g, hg, eg⟩ := hg y'
      have cg : Continuous fun t => g (q t) := by
        simpa only [eg, Function.comp_def] using
          (dominated μ cf cB bd).continuous.comp (.prodMk_right y')
      have cauchy :=
        (UpperHalfPlane.mdifferentiable_iff.mp hg |>.mono hc).circleIntegral_sub_inv_smul hy
      simp only [Function.comp_apply, smul_eq_mul, ofComplex_apply] at cauchy
      simp only [eg, Amp.sub_apply, Amp.smul_apply, Amp.point_apply _ cg, Amp.build_apply adm cg,
        e, cauchy, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero, sub_self]) x
    simpa only [Amp.sub_apply, Amp.smul_apply, Amp.point_apply _ cx, Amp.build_apply adm cx,
      sub_eq_zero] using this
  have disc (z : ℍ) : ∃ R > 0, closedBall (z : ℂ) R ⊆ {z | 0 < z.im} :=
    nhds_basis_closedBall.mem_iff.mp (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  refine ⟨fun z => F x (s z), UpperHalfPlane.mdifferentiable_iff.mpr fun w hw => ?_, fun y => ?_⟩
  · obtain ⟨R, hR, hc⟩ := disc ⟨w, hw⟩
    have d := Complex.hasDerivAt_circleIntegral_sub_inv_smul (w := w)
      ((cx.comp_continuousOn (path hc)).circleIntegrable hR.le) (by simp [abs_of_pos hR, hR.ne])
    refine ((d.const_mul (2 * π * Complex.I)⁻¹).congr_of_eventuallyEq
      ?_).differentiableAt.differentiableWithinAt
    filter_upwards [ball_mem_nhds w hR] with v hv
    have ev : (q (s (ofComplex v)) : ℂ) = v := by
      rw [e, ofComplex_apply_of_im_pos (hc (ball_subset_closedBall hv))]
    have := cauchy hR hc (y := s (ofComplex v)) (by rwa [ev])
    rwa [ev] at this
  · obtain ⟨R, hR, hc⟩ := disc (q y)
    have := cauchy hR hc (y := s (q y)) (by rw [e]; exact mem_ball_self hR)
    rw [e] at this
    exact (cauchy hR hc (mem_ball_self hR)).trans this.symm

end Gram
end Arch
end OAI.NumberTheory.RankCircuits.LT
