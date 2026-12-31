/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Local

/-!
# Deconvolving positive quadratic angular features

For a sufficiently narrow bump, any product of two normalized wave
features is its convolution (weighted in log frequency) with a
uniformly bounded nonnegative function.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

namespace Deconvolve

abbrev V := ℝ × ℍ
abbrev Lin (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F
abbrev Covec := Lin V ℝ
abbrev Form := Lin V Covec

def point (g : G) : V := (1, g)

@[simp] lemma norm_point (g : G) : ‖point g‖ = 1 := by simp [point, Prod.norm_def]

@[fun_prop] lemma continuous_point : Continuous (point (G := G)) := by
  unfold point; fun_prop

def lin (q : ℍ) : Covec :=
  ContinuousLinearMap.fst ℝ ℝ ℍ + (4 : ℝ) • (innerSL ℝ q).comp (ContinuousLinearMap.snd ℝ ℝ ℍ)

lemma lin_apply (q : ℍ) (x : V) : lin q x = x.1 + 4 * ⟪x.2, q⟫ := by
  rw [real_inner_comm]; rfl

lemma norm_lin {q : ℍ} (hq : ‖q‖ ≤ 1/8) : ‖lin q‖ ≤ 3/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [lin_apply, Real.norm_eq_abs]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
  have h₁ : |x.1| ≤ ‖x‖ := le_max_left ..
  have h₂ : |⟪x.2,q⟫| ≤ ‖x‖ * (1/8) :=
    (abs_real_inner_le_norm ..).trans
      (mul_le_mul (le_max_right ..) hq (norm_nonneg _) (norm_nonneg _))
  linarith

lemma half_le_lin {q : ℍ} (hq : ‖q‖ ≤ 1/8) (g : G) : 1/2 ≤ lin q (point g) := by
  rw [lin_apply]
  have h := abs_le.mp (abs_real_inner_le_norm (g : ℍ) q)
  rw [QGroup.norm_coe, one_mul] at h
  simp only [point]; linarith

/-- Encode an angular feature as the diagonal of a real bilinear form. -/
def form (q r : ℍ) : Form := (lin q).smulRight (lin r)

lemma norm_form {q r : ℍ} (hq : ‖q‖ ≤ 1/8) (hr : ‖r‖ ≤ 1/8) :
    ‖form q r‖ ≤ 4 := by
  rw [form, ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_mul (norm_lin hq) (norm_lin hr) (norm_nonneg _) (by norm_num)).trans (by norm_num)

open ContinuousLinearMap in
def eval (g : G) : Form →L[ℝ] ℝ := (apply ℝ ℝ (point g)).comp (apply ℝ Covec (point g))

lemma abs_eval_le (g : G) (A : Form) : |eval g A| ≤ ‖A‖ := by
  change |A (point g) (point g)| ≤ ‖A‖
  simpa only [norm_point, mul_one, Real.norm_eq_abs] using A.le_opNorm₂ (point g) (point g)

@[fun_prop] lemma continuous_eval (A : Form) : Continuous (fun g : G => eval g A) := by
  change Continuous (fun g : G => A (point g) (point g))
  fun_prop

lemma eval_form (q r : ℍ) (g : G) :
    eval g (form q r) = lin q (point g) * lin r (point g) := rfl

open ContinuousLinearMap in
/-- Precompose both arguments with the same rotation. -/
def pull (g : G) : Lin Form Form :=
  let L := ContinuousLinearMap.mul ℝ V (point g)
  compL ℝ V Covec Covec ((compL ℝ V V ℝ).flip L) ∘L (compL ℝ V V Covec).flip L

@[fun_prop] lemma continuous_pull : Continuous (pull (G := G)) := by
  unfold pull
  fun_prop

lemma eval_pull (g h : G) (A : Form) :
    eval h (pull g A) = eval (g * h) A := by
  change A (point g * point h) (point g * point h) = _
  rw [show point g * point h = point (g * h) by exact Prod.ext (one_mul _) rfl]
  rfl

lemma integrable_form (U : Profile G) (A : Form) :
    Integrable (fun z => (z.R * U z) • pull z.g⁻¹ A) (kappa G) := by
  have hc : Continuous (fun g : G => pull g A) := by fun_prop
  obtain ⟨b, h⟩ := isCompact_univ.bddAbove_image hc.norm.continuousOn
  exact U.integrable_R.smul_bdd b (hc.comp Z.continuous_g.inv).aestronglyMeasurable
    (.of_forall fun z => h ⟨z.g⁻¹, trivial, rfl⟩)

/-- Average the forms themselves, so evaluation commutes with the integral. -/
def avg (U : Profile G) : Form →ₗ[ℝ] Form where
  toFun A := ∫ z, (z.R * U z) • pull z.g⁻¹ A ∂kappa G
  map_add' A B := by
    simp only [map_add, smul_add]
    exact integral_add (integrable_form U A) (integrable_form U B)
  map_smul' c A := by
    simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply]

lemma eval_avg (U : Profile G) (A : Form) (g : G) :
    eval g (avg U A) = ∫ z, z.R * U z * eval (z.g⁻¹ * g) A ∂kappa G := by
  refine ((eval g).integral_comp_comm (integrable_form U A)).symm.trans ?_
  simp only [map_smul, eval_pull, smul_eq_mul]

/-- Select the support by continuity in operator norm. -/
def narrow (G : QGroup) : Set (Z G) :=
  {z | ‖pull z.g⁻¹ - ContinuousLinearMap.id ℝ Form‖ ≤ 1/50}

lemma narrow_mem : narrow G ∈ 𝓝 (1 : Z G) := by
  have hc : Continuous (fun z : Z G => ‖pull z.g⁻¹ - ContinuousLinearMap.id ℝ Form‖) := by
    fun_prop
  have h : pull (1 : G) = ContinuousLinearMap.id ℝ Form := by
    refine ContinuousLinearMap.ext fun A => ContinuousLinearMap.ext fun x =>
      ContinuousLinearMap.ext fun y => ?_
    change A ((1 : V) * x) ((1 : V) * y) = A x y
    rw [one_mul, one_mul]
  apply hc.continuousAt (x := 1) (Iic_mem_nhds _)
  simp [Z.g_one, h]

variable {U : Profile G} (hm : U.comass = 1) (hs : U.support ⊆ narrow G)
include hm hs

lemma avg_sub_bound (A : Form) : ‖avg U A - A‖ ≤ (1/50) * ‖A‖ := by
  have bound (z : Z G) : ‖(z.R * U z) • pull z.g⁻¹ A - (z.R * U z) • A‖ ≤
      z.R * U z * (1/50 * ‖A‖) := by
    have hu := mul_nonneg z.R_pos.le (U.nonneg z)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hu]
    by_cases hz : U z = 0
    · simp [hz]
    have hg : ‖pull z.g⁻¹ - ContinuousLinearMap.id ℝ Form‖ ≤ 1/50 := hs hz
    exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ A).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg A))) hu
  have h := norm_integral_le_of_norm_le (U.integrable_R.mul_const _) (.of_forall bound)
  rw [integral_sub (integrable_form U A) (U.integrable_R.smul_const A), integral_smul_const,
    integral_mul_const, ← Profile.comass, hm, one_smul, one_mul] at h
  exact h

lemma surj_avg : Function.Surjective (avg U) := by
  apply LinearMap.surjective_of_injective
  apply (injective_iff_map_eq_zero _).mpr
  intro A hA
  have h := avg_sub_bound hm hs A
  rw [hA, zero_sub, norm_neg A] at h
  apply (norm_eq_zero (a := A)).mp
  linarith! [norm_nonneg A]

def angular (q r : ℍ) (g : G) : ℝ := lin q (point g) * lin r (point g)

omit hm hs in
lemma angular_range {q r : ℍ} (hq : ‖q‖ ≤ 1/8) (hr : ‖r‖ ≤ 1/8) (g : G) :
    angular q r g ∈ Icc (1/4) 4 := by
  refine ⟨?_, ?_⟩
  · rw [show (1/4 : ℝ) = 1/2 * (1/2) by norm_num]
    exact mul_le_mul (half_le_lin hq _) (half_le_lin hr _) (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (half_le_lin hq _))
  · rw [angular, ← eval_form]
    linarith [abs_le.mp (abs_eval_le g (form q r)), norm_form hq hr]

/-- A bounded nonnegative deconvolution. -/
theorem pos_preimage {q r : ℍ} (hq : ‖q‖ ≤ 1 / 8) (hr : ‖r‖ ≤ 1 / 8)
    : ∃ f : G → ℝ,
      Continuous f ∧ (∀ g, f g ∈ Icc 0 5)
        ∧ ∀ g, ∫ z, z.R * U z * f (z.g⁻¹ * g) ∂kappa G = angular q r g := by
  obtain ⟨A, hA⟩ := surj_avg hm hs (form q r)
  have he := avg_sub_bound hm hs A
  rw [hA] at he
  have hb : ‖form q r - A‖ ≤ 1 / 8 := by
    have ht := norm_sub_le (form q r) (form q r - A)
    rw [sub_sub_cancel] at ht
    linarith! [norm_form hq hr]
  refine ⟨_, continuous_eval A, fun g => ?_, fun g => ?_⟩
  · have h := abs_le.mp (abs_eval_le g (form q r - A))
    rw [map_sub, eval_form, ← angular] at h
    obtain ⟨hl, hu⟩ := angular_range hq hr g
    constructor <;> linarith
  · rw [← eval_avg, hA, eval_form]; rfl

end Deconvolve
end OAI.NumberTheory.BSD.RADCOM.C09.Energy
