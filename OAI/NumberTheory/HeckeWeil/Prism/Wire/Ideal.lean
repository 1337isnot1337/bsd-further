/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Recenter
import OAI.NumberTheory.HeckeWeil.Window.Density

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T OAI.NumberTheory.Transcendence.Tensor Real MeasureTheory
open scoped RealInnerProductSpace

variable {R : Type}
variable (v : Studio R)

open ProbabilityTheory

lemma ideal_eval (f : Plane → ℝ) (hf : Integrable f (stdGaussian Plane)) :
    Integrable (fun p => idealPDF p * f p.2) coneVolume ∧
    (∫ p, idealPDF p * f p.2 ∂coneVolume) = ∫ z, f z ∂stdGaussian Plane := by
  let g (x : ℝ) := rexp (-x)
  let h z := Win.Phys.rho z * f z
  have eq (p) : idealPDF p * f p.2 = g p.1 * h p.2 := by
    simp only [idealPDF, U, g, h, Win.Phys.rho, neg_add, exp_add, neg_div]; ring
  have e : ∫ x in Set.Ioi 0, g x = 1 := by unfold g; rw [integral_exp_neg_Ioi]; simp
  have ig : IntegrableOn g (Set.Ioi 0) :=
    of_not_not fun i => one_ne_zero (e.symm.trans (integral_undef i))
  simp only [eq, coneVolume]
  refine ⟨ig.integrable.mul_prod (Win.Phys.integrable_rho_iff.mpr hf), ?_⟩
  rw [integral_prod_mul, e, one_mul]
  exact Win.Phys.integral_rho _

/-- Tape maximum test. -/
def test (x : Plane) (s : ℝ) (z : Plane) := (s * ⟪x, z⟫)⁺

/-- Expected maximum after scaling. -/
def quoteAt (x : Plane) (s : ℝ) := ∫ z, test x s z ∂stdGaussian Plane

lemma field_eq (x y : Plane) (p) :
    v.fieldTest x y (v.focus p) =
      test x √v.δ p.2 - test y √v.δ p.2 + 2 * v.B := by
  have c (a : Plane) : chart a (v.focus p) = test a √v.δ p.2 := by
    simp [chart, pair, posn, dest, cloud, focus, WithLp.prod_inner_apply,
      real_inner_smul_right, test, posPart_def]
  simp [fieldTest, signal, c]; ring

lemma test_int (x : Plane) (s : ℝ) : Integrable (test x s) (stdGaussian Plane) :=
  ((IsGaussian.integrable_id.const_inner x).const_mul s).sup (integrable_const 0)

lemma projection (a : Plane) :
    Measure.map (innerSL ℝ a) (stdGaussian Plane) =
      Measure.map (‖a‖ * ·) (gaussianReal 0 1) := by
  rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
    integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  rw [mul_zero]
  congr 1
  ext; simp

lemma quote_call (x : Plane) (s : ℝ) :
    quoteAt x s = ∫ z, (‖x‖ * s * z)⁺ ∂gaussianReal 0 1 := by
  let f (t : ℝ) := (s * t)⁺
  calc
    _ = ∫ z, f z ∂(stdGaussian Plane).map (innerSL ℝ x) := by
      rw [integral_map (by fun_prop) (by unfold f; fun_prop)]; rfl
    _ = _ := by
      rw [projection, integral_map (by fun_prop) (by unfold f; fun_prop)]
      refine integral_congr_ae (.of_forall fun z => ?_)
      unfold f; ring_nf

lemma quote_home (s : ℝ) : quoteAt 0 s = 0 := by simp [quote_call]

variable [WidthRules]

lemma W_nonneg : 0 ≤ v.W := width_nonneg _

lemma norm_le {x : Plane} (hx : v.Covers x) : ‖x‖ ≤ v.W := by
  rw [v.W_eq]
  rcases hx with rfl | rfl <;> simp

lemma test_spread {x : Plane} (hx : v.Covers x) (s t : ℝ) (z : Plane) :
    |test x s z - test x t z| ≤ |s - t| * (v.W * ‖z‖) := by
  refine (abs_max_sub_max_le_max _ 0 _ 0).trans (max_le ?_ ?_)
  · rw [← sub_mul, abs_mul]
    gcongr
    exact (abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (v.norm_le hx) (norm_nonneg _))
  · simpa using mul_nonneg (abs_nonneg (s - t)) (mul_nonneg v.W_nonneg (norm_nonneg z))

variable [Finite R] [Nonempty R]

lemma field_bound {x y : Plane} (hx : v.Covers x) (hy : v.Covers y) (p) :
    |v.fieldTest x y (v.focus p)| ≤ (2 * v.W) * v.δ * (1 + ‖p‖) := by
  have w := v.W_nonneg
  have d := v.δ_pos
  have s {a : Plane} (ha : v.Covers a) : |test a √v.δ p.2| ≤ v.δ * (v.W * ‖p‖) := by
    have h0 : test a 0 p.2 = 0 := by simp [test]
    rw [← sub_zero (test a _ _), ← h0]
    refine (v.test_spread ha _ _ _).trans ?_
    rw [sub_zero, abs_of_nonneg (sqrt_nonneg _)]
    gcongr
    · rw [sqrt_le_iff]; constructor <;> nlinarith [v.δ_one]
    · exact le_max_right _ _
  rw [field_eq, abs_le, B]
  constructor <;> linarith [abs_le.mp (s hx), abs_le.mp (s hy), mul_nonneg w d.le]

/-- Gaussian norm mean. -/
def moment := ∫ z : Plane, ‖z‖ ∂stdGaussian Plane

omit [WidthRules] in
lemma moment_nonneg : 0 ≤ moment := integral_nonneg fun _ => norm_nonneg _

lemma quote_spread {x : Plane} (hx : v.Covers x) :
    |quoteAt x √v.δ - quoteAt x √v.L| ≤ v.b * moment := by
  have e : |√v.δ - √v.L| ≤ v.D := by
    rw [δ, abs_of_nonneg (sub_nonneg.mpr
      (sqrt_le_sqrt (le_add_of_nonneg_right v.D_pos.le))), sub_le_iff_le_add]
    rw [sqrt_le_iff]
    constructor <;> nlinarith [sqrt_nonneg v.L, v.D_one, sq_sqrt v.L_nonneg]
  rw [quoteAt, quoteAt, ← integral_sub (test_int ..) (test_int ..), moment,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (IsGaussian.integrable_id.norm.const_mul _) ?_
  refine .of_forall fun z => (v.test_spread hx _ _ z).trans ?_
  change _ ≤ v.W * v.D * ‖z‖
  rw [mul_comm v.W v.D, mul_assoc]
  exact mul_le_mul_of_nonneg_right e (mul_nonneg v.W_nonneg (norm_nonneg _))

lemma readout_le {x y : Plane} (hx : v.Covers x) (hy : v.Covers y) :
    v.readout x y ≤ quoteAt x √v.L - quoteAt y √v.L + 2 * v.B +
      2 * v.W * readingC + 2 * v.b * moment := by
  let f z := test x √v.δ z - test y √v.δ z
  have i : Integrable f (stdGaussian Plane) := (test_int ..).sub (test_int ..)
  obtain ⟨j, e⟩ := ideal_eval (fun z => f z + 2 * v.B) (i.add (integrable_const _))
  rw [recenter]
  simp only [field_eq]
  refine (v.reading (by unfold f test; fun_prop) j
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) v.W_nonneg)
    (fun p => (v.field_eq x y p) ▸ v.field_bound hx hy p)).trans ?_
  change (∫ p, idealPDF p * (f p.2 + 2 * v.B) ∂coneVolume) + _ ≤ _
  rw [e, integral_add i (integrable_const _), integral_sub (test_int ..) (test_int ..),
    integral_const, probReal_univ, one_smul]
  change quoteAt x √v.δ - quoteAt y √v.δ + _ + _ ≤ _
  linarith [abs_le.mp (v.quote_spread hx), abs_le.mp (v.quote_spread hy)]

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
