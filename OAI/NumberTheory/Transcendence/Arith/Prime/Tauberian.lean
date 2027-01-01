/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.PNT
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A Tauberian lemma by Fourier testing

We will already have a Chebyshev bound, so use an elementary version
for bounded functions `f`. If the Laplace transform extends continuously
to the closed right half-plane, convolutions against kernels with compact
Fourier support (and some regularity) tend to zero. Use a nonnegative
kernel and the slow decrease hypothesis to conclude.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian

open Filter MeasureTheory FourierTransform
open scoped Topology ComplexConjugate SchwartzMap

/-! ### Kernel -/

structure Pair where
  K : ℝ → ℝ
  g : ℝ → ℂ
  nn (t) : 0 ≤ K t
  int : Integrable K
  pos : 0 < ∫ t, K t
  cts : Continuous g
  cpt : HasCompactSupport g
  fourier (t) : 𝓕 g t = K t

/-- The squared Fourier transform of an even bump function. -/
theorem kernel : Nonempty Pair := by
  let b : ContDiffBump (0 : ℝ) := default
  have cp : HasCompactSupport fun x => (b x : ℂ) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let h := cp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hh (x) : h x = b x := rfl
  have real (t) : conj (𝓕 h t) = 𝓕 h t := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_conj,
      ← integral_neg_eq_self]
    simp [hh, b.neg, ← Complex.exp_conj, map_ofNat]
  have hi : Integrable fun t => ‖𝓕 h t‖ ^ 2 :=
    ((𝓕 h).memLp _ volume).integrable_norm_pow (by norm_num)
  refine ⟨_, convolution h h (ContinuousLinearMap.mul ℂ ℂ) volume, fun _ => sq_nonneg _, hi, ?_,
    cp.continuous_convolution_right _ h.integrable.locallyIntegrable h.continuous,
    cp.convolution _ cp, fun t => ?_⟩
  · apply integral_pos_of_integrable_nonneg_nonzero ((𝓕 h).continuous.norm.pow 2) hi
      (fun _ => sq_nonneg _) (x := 0)
    have : 𝓕 h 0 = ((∫ t, b t : ℝ) : ℂ) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
      simp [hh, integral_complex_ofReal]
    simp [this, b.integral_pos.ne']
  · rw [Real.fourier_mul_convolution_eq h.integrable h.integrable, ← SchwartzMap.fourier_coe,
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, real]

/-! ### Abel limit -/

theorem swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    : ∫ x, 𝓕 f x * g x = ∫ y, f y * 𝓕 g y := by
  simpa using!
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) Real.continuous_fourierChar
      continuous_inner hf hg)

structure Data (f : ℝ → ℝ) (B : ℝ) (L : ℂ → ℂ) : Prop where
  meas : Measurable f
  bound (t) : |f t| ≤ B
  neg (t) : t < 0 → f t = 0
  cts : ContinuousOn L {s | 0 ≤ s.re}
  laplace (s : ℂ) : 0 < s.re → L s = ∫ t : ℝ, Complex.exp (-s * t) * f t

variable {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ} (d : Data f B L)

theorem integrableOn_exp_neg_mul {s : ℂ} (hs : 0 < s.re) (a : ℝ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t)) (Set.Ici a) :=
  (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) a)

/-- Exponential damping with positive real part is integrable against a bounded
measurable function that vanishes on the negative half-line. -/
theorem laplace_integrable (meas : Measurable f) (bound : ∀ t, |f t| ≤ B)
    (neg : ∀ t, t < 0 → f t = 0) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun t : ℝ => Complex.exp (-s * t) * f t) := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Set.Ici 0)
  · exact (integrableOn_exp_neg_mul hs 0).integrable.mul_bdd (c := B)
      (Complex.measurable_ofReal.comp meas).aestronglyMeasurable
      (ae_of_all _ fun t => by simpa using bound t)
  · intro t ht
    have ht' : t < 0 := by simpa using ht
    simp [neg t ht']

def damp (f : ℝ → ℝ) (ε t : ℝ) := Complex.exp (-(ε : ℂ) * t) * f t

def z (ε c y : ℝ) : ℂ := ε + 2 * Real.pi * Complex.I * (y / c : ℝ)

theorem z_cts (c : ℝ) : Continuous (fun p : ℝ × ℝ => z p.1 c p.2) := by
  unfold z
  fun_prop

theorem z_re (ε c y) : (z ε c y).re = ε := by simp [z, Complex.div_re]

namespace Data
include d

theorem Bnn : 0 ≤ B := (abs_nonneg _).trans (d.bound 0)

theorem damp_norm {ε} (h : 0 ≤ ε) (t : ℝ) : ‖damp f ε t‖ ≤ B := by
  by_cases ht : t < 0
  · simpa [damp, d.neg t ht] using d.Bnn
  rw [damp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (d.bound t)
  simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (not_lt.mp ht)

theorem damp_meas (ε) : Measurable (damp f ε) := by
  unfold damp
  have := d.meas
  fun_prop

theorem damp_int {ε} (h : 0 < ε) : Integrable (damp f ε) :=
  laplace_integrable d.meas d.bound d.neg (s := ε) h

theorem transformed {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x y : ℝ)
    : 𝓕 (fun t => damp f ε (x + c * t)) y
      = Complex.exp ((↑(-2 * Real.pi * y * (-(x / c))) : ℂ) * Complex.I)
        * ((|c⁻¹| : ℝ) • L (z ε c y)) := by
  rw [d.laplace _ (by rwa [z_re]), ← integral_add_left_eq_self _ x,
    ← Measure.integral_comp_mul_left, ← integral_const_mul, Real.fourier_real_eq_integral_exp_smul]
  congr with t
  rw [damp, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  suffices (↑(-2 * Real.pi * t * y) : ℂ) * Complex.I + -(ε : ℂ) * ↑(x + c * t)
      = (↑(-2 * Real.pi * y * (-(x / c))) : ℂ) * Complex.I + - z ε c y * ↑(x + c * t) by
    rw [this]
  unfold z
  push_cast
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring

variable (p : Pair)

theorem prelimit {ε c : ℝ} (h : 0 < ε) (hc : c ≠ 0) (x : ℝ)
    : ∫ t, (p.K t : ℂ) * damp f ε (x + c*t)
      = 𝓕 (fun y => p.g y * ((|c⁻¹| : ℝ) • L (z ε c y))) (-(x / c)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [← p.fourier]
  rw [swap (p.cts.integrable_of_hasCompactSupport p.cpt)
    (((d.damp_int h).comp_add_left x).comp_mul_left' hc)]
  congr with y
  rw [d.transformed h hc, smul_eq_mul, mul_left_comm]

theorem limit {c : ℝ} (hc : c ≠ 0) (x : ℝ)
    : ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ)
      = 𝓕 (fun y => p.g y * ((|c⁻¹| : ℝ) • L (z 0 c y))) (-(x / c)) := by
  have hl : Tendsto
      (fun ε => ∫ t, (p.K t : ℂ) * damp f ε (x + c*t))
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t, p.K t * f (x + c*t) : ℝ) : ℂ)) := by
    rw [← integral_complex_ofReal]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => p.K t * B)
    · exact Eventually.of_forall fun ε =>
        (p.int.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul
          ((d.damp_meas ε).comp (by fun_prop)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε h
      filter_upwards with t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nn t)]
      exact mul_le_mul_of_nonneg_left (d.damp_norm (le_of_lt h) _) (p.nn t)
    · exact p.int.mul_const B
    · filter_upwards with t
      have : ContinuousWithinAt (fun ε => (p.K t : ℂ) * damp f ε (x + c * t)) (Set.Ioi 0) 0 := by
        unfold damp
        fun_prop
      simpa [ContinuousWithinAt, damp] using this
  have hr : ContinuousOn
      (fun ε => 𝓕 (fun y => p.g y * ((|c⁻¹| : ℝ) • L (z ε c y))) (-(x / c)))
      (Set.Ici 0) := by
    simp_rw [Real.fourier_real_eq_integral_exp_smul]
    apply continuousOn_integral_of_compact_support p.cpt
    · have hc' : ContinuousOn (fun w : ℝ × ℝ => L (z w.1 c w.2)) (Set.Ici 0 ×ˢ Set.univ) :=
        d.cts.comp' (z_cts c).continuousOn fun _ hw => Set.mem_ofPred.mpr (by rw [z_re]; exact hw.1)
      have ce : Continuous (fun w : ℝ × ℝ =>
          Complex.exp ((↑(-2 * Real.pi * w.2 * (-(x / c))) : ℂ) * Complex.I)) := by
        fun_prop
      exact ce.continuousOn.smul ((p.cts.comp continuous_snd).continuousOn.mul
        ((continuousOn_const (c := |c⁻¹|)).smul hc'))
    · intro ε t _ ht
      rw [image_eq_zero_of_notMem_tsupport ht, zero_mul, smul_zero]
  apply tendsto_nhds_unique hl
  apply ((hr 0 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with ε h
  exact (d.prelimit p h hc x).symm

def test (p : Pair) (f : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ t, p.K t * f (x + c*t)

theorem tendsto_test {c : ℝ} (hc : 0 < c) : Tendsto (test p f c) atTop (𝓝 0) := by
  have : Tendsto (fun x => (test p f c x : ℂ)) atTop (𝓝 0) := by
    simp_rw [test, d.limit p hc.ne']
    exact (Real.zero_at_infty_fourier _).comp <| Tendsto.mono_right
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hc)) atBot_le_cocompact
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp this

theorem int_test (c x : ℝ) : Integrable (fun t => p.K t * f (x + c * t)) :=
  p.int.mul_bdd (c := B)
    (d.meas.comp (show Measurable (fun t => x + c * t) by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun t => by simpa using d.bound (x + c * t))

/-! ### Unsmoothing -/

theorem visits {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (s : ℝ) (hs : |s| = 1)
    : ∀ᶠ x in atTop, ∃ y : ℝ, |y - x| < δ ∧ s * f y < ε := by
  obtain ⟨p⟩ := kernel
  -- The mass of a large ball, multiplied by (B + ε), exceeds B times the total mass.
  have cover : AECover volume atTop (fun R : ℝ => Metric.ball (0 : ℝ) R) :=
    aecover_ball tendsto_id
  have mass := cover.integral_tendsto_of_countably_generated (p.int.mul_const (B + ε))
  have gap : (∫ t, p.K t * B) < ∫ t, p.K t * (B + ε) := by
    rw [integral_mul_const, integral_mul_const]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right B hε) p.pos
  obtain ⟨R, hR, hmass⟩ :=
    ((eventually_gt_atTop 0).and (mass.eventually (lt_mem_nhds gap))).exists
  let c := δ / R
  have hc : 0 < c := div_pos hδ hR
  have ht := ((d.tendsto_test p hc).const_mul s).const_add (∫ t, p.K t * B)
  rw [mul_zero, add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hmass)] with x hx
  by_contra! h
  -- B + s * f is nonnegative everywhere and at least B + ε on the scaled ball.
  have hi := (p.int.mul_const B).fun_add ((d.int_test p c x).const_mul s)
  apply not_le.mpr hx
  rw [test, ← integral_const_mul,
    ← integral_add (p.int.mul_const B) ((d.int_test p c x).const_mul s)]
  refine le_trans ?_ (setIntegral_le_integral (s := Metric.ball 0 R) hi ?_)
  · apply setIntegral_mono_on (p.int.mul_const _).integrableOn hi.integrableOn
      measurableSet_ball
    intro t ht
    have hδ' : |x + c * t - x| < δ := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hc]
      rw [Metric.mem_ball, Real.dist_0_eq_abs] at ht
      exact (mul_lt_mul_of_pos_left ht hc).trans_eq (div_mul_cancel₀ δ hR.ne')
    rw [mul_left_comm s, ← mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (h _ hδ')) (p.nn t)
  · filter_upwards with t
    have hb : |s * f (x + c * t)| ≤ B := by
      simpa [abs_mul, hs] using d.bound (x + c * t)
    change 0 ≤ p.K t * B + s * (p.K t * f (x + c * t))
    rw [mul_left_comm s, ← mul_add]
    exact mul_nonneg (p.nn t) (neg_le_iff_add_nonneg'.mp (abs_le.mp hb).1)

end Data

public theorem tendsto_of_slowDecrease
    (meas : Measurable f) (bound : ∀ t, |f t| ≤ B) (neg : ∀ t, t < 0 → f t = 0)
    (cts : ContinuousOn L {s | 0 ≤ s.re})
    (laplace : ∀ s : ℂ, 0 < s.re → L s = ∫ t : ℝ, Complex.exp (-s * t) * f t)
    (slow : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ → f x ≤ f y + ε)
    : Tendsto f atTop (𝓝 0) := by
  have d : Data f B L := ⟨meas, bound, neg, cts, laplace⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := slow _ (half_pos hε)
  have v := d.visits (half_pos hδ) (half_pos hε)
  filter_upwards [eventually_ge_atTop δ,
    (tendsto_atTop_add_const_right atTop (δ/2) tendsto_id).eventually (v 1 (by simp)),
    (tendsto_atTop_add_const_right atTop (-(δ/2)) tendsto_id).eventually (v (-1) (by simp))]
    with x hx h₁ h₂
  obtain ⟨y, hxy, hy⟩ := h₁
  obtain ⟨z, hxz, hz⟩ := h₂
  simp only [id_eq, abs_lt] at hxy hxz
  rw [Real.dist_0_eq_abs, abs_lt]
  constructor
  · linarith [h z x (by linarith) (by linarith) (by linarith)]
  · linarith [h x y (by linarith) (by linarith) (by linarith)]

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT.Tauberian

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter MeasureTheory
open scoped Topology
open Real (log exp)

@[expose]
public def primes (n : ℕ) : Finset Nat.Primes := (Finset.range (n + 1)).subtype _

public theorem mem_primes {p : Nat.Primes} {n} : p ∈ primes n ↔ p.val ≤ n := by
  rw [primes]
  exact Finset.mem_subtype.trans (Finset.mem_range.trans Nat.lt_succ_iff)

/-- The boundary hypothesis for bounded weight `m`. -/
@[expose]
public def Boundary (m : Nat.Primes → ℝ) : Prop :=
  ∃ F : ℂ → ℂ,
    ContinuousOn F {s | 1 ≤ s.re}
      ∧ ∀ s : ℂ,
        1 < s.re
          → HasSum
            (fun p : Nat.Primes => (m p * log p.val : ℝ) * Complex.exp (-s * log p.val))
            (F s + 1 / (s - 1))

namespace Tauberian

theorem cheb_eq (x : ℝ) : Chebyshev.theta x = ∑ p ∈ primes ⌊x⌋₊, log p.val := by
  rw [Chebyshev.theta_eq_sum_primesLE, Nat.primesLE_eq_filter_range, primes]
  exact (Finset.sum_subtype_eq_sum_filter (fun n : ℕ => log n)).symm

theorem log_nn (p : Nat.Primes) : 0 ≤ log p.val := Real.log_nonneg (mod_cast p.prop.one_lt.le)

def theta (m : Nat.Primes → ℝ) (x : ℝ) : ℝ := ∑ p ∈ primes ⌊x⌋₊, m p * log p.val

public structure Weight (m : Nat.Primes → ℝ) (C : ℝ) : Prop where
  nn (p) : 0 ≤ m p
  bound (p) : m p ≤ C

namespace Weight
variable {m : Nat.Primes → ℝ} {C : ℝ} (w : Weight m C)
include w

public theorem c : 0 ≤ C :=
  (w.nn ⟨2, Nat.prime_two⟩).trans (w.bound _)

theorem summand_nn (p) : 0 ≤ m p * log p.val := mul_nonneg (w.nn p) (log_nn p)

theorem theta_nn (x) : 0 ≤ theta m x := Finset.sum_nonneg fun _ _ => w.summand_nn _

theorem theta_mono : Monotone (theta m) := fun _ _ hxy =>
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans (Nat.floor_mono hxy)))
    (fun _ _ _ => w.summand_nn _)

theorem theta_le {x} (hx : 0 ≤ x) : theta m x ≤ C * log 4 * x := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx) w.c)
  rw [cheb_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (w.bound _) (log_nn _)

def g (m : Nat.Primes → ℝ) (t : ℝ) := theta m (exp t) * exp (-t)
def error (m : Nat.Primes → ℝ) (t : ℝ) := g m t - (Set.Ici (0 : ℝ)).indicator (fun _ => 1) t

omit w in
theorem cutoff {p : Nat.Primes} {t} : p ∈ primes ⌊exp t⌋₊ ↔ log p.val ≤ t := by
  rw [mem_primes, Nat.le_floor_iff (Real.exp_pos t).le,
    Real.log_le_iff_le_exp (Nat.cast_pos.mpr p.prop.pos)]

omit w in
theorem negative {t} (ht : t < 0) : error m t = 0 := by
  have h : theta m (exp t) = 0 :=
    Finset.sum_eq_zero fun p hp => (not_le.mpr ht ((log_nn p).trans (cutoff.mp hp))).elim
  simp [error, g, h, ht.not_ge]

theorem g_nn (t) : 0 ≤ g m t := mul_nonneg (w.theta_nn _) (Real.exp_pos _).le

theorem g_le (t) : g m t ≤ C * log 4 := by
  rw [g, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  exact w.theta_le (Real.exp_pos _).le

theorem error_bound (t) : |error m t| ≤ C * log 4 + 1 := by
  rw [error, Set.indicator, abs_le]
  split <;> constructor <;> linarith [w.g_nn t, w.g_le t]

theorem error_meas : Measurable (error m) :=
  ((w.theta_mono.measurable.comp Real.measurable_exp).mul
    (Real.measurable_exp.comp measurable_id.neg)).sub (measurable_const.indicator measurableSet_Ici)

theorem slow (ε : ℝ) (hε : 0 < ε)
    : ∃ δ, 0 < δ ∧ ∀ x y, 0 ≤ x → x ≤ y → y ≤ x + δ → error m x ≤ error m y + ε := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε (C * log 4)
  refine ⟨δ, hδ, fun x y hx hxy hyd => ?_⟩
  -- Monotonicity of theta leaves only the loss from exponential decay.
  have lower : g m x * (1 - δ) ≤ g m y := by
    calc
      _ ≤ g m x * exp (-δ) :=
        mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg δ) (w.g_nn x)
      _ ≤ g m y := by
        rw [g, g, mul_assoc, ← Real.exp_add]
        exact mul_le_mul (w.theta_mono (Real.exp_le_exp.mpr hxy))
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (w.theta_nn _)
  have loss := (mul_le_mul_of_nonneg_right (w.g_le x) hδ.le).trans_lt hsmall
  simp [error, hx, hx.trans hxy]
  linarith

omit w in
/-- Translation preserves both the integral and the integral of the norm.
Thus summability of the coefficients suffices to integrate the series termwise. -/
theorem integral_translates {ι : Type} [Countable ι] {a : ι → ℂ} {A : ℂ}
    (ha : HasSum a A) {k : ℝ → ℂ} (hk : Integrable k) (u : ι → ℝ) :
    (∫ t, ∑' i, a i * k (t - u i)) = A * ∫ t, k t := by
  have hi := hasSum_integral_of_summable_integral_norm
    (fun i => (hk.comp_sub_right (u i)).const_mul (a i))
    ((ha.summable.norm.mul_right (∫ t, ‖k t‖)).congr fun i => by
      rw [← integral_sub_right_eq_self (fun t => ‖k t‖) (u i), ← integral_const_mul]
      simp only [norm_mul])
  simp_rw [integral_const_mul, integral_sub_right_eq_self] at hi
  exact hi.unique (ha.mul_right _)

def ray (s : ℂ) : ℝ → ℂ := (Set.Ici 0).indicator (fun t => Complex.exp (-s * t))

omit w in
theorem ray_int {s : ℂ} (hs : 0 < s.re) : Integrable (ray s) :=
  (integrableOn_exp_neg_mul hs 0).integrable_indicator measurableSet_Ici

omit w in
theorem integral_ray {s : ℂ} (hs : 0 < s.re) : ∫ t, ray s t = 1 / s := by
  rw [ray, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simpa), neg_div_neg_eq]
  simp

omit w in
/-- Each prime contributes a copy of the same exponential starting at log p. -/
theorem laplace_g {s A : ℂ} (hs : 0 < (s + 1).re)
    (ha : HasSum (fun p : Nat.Primes =>
      (m p * log p.val : ℝ) * Complex.exp (-(s + 1) * log p.val)) A) :
    (∫ t : ℝ, Complex.exp (-s * t) * g m t) = A / (s + 1) := by
  rw [← mul_one_div, ← integral_ray hs, ← integral_translates ha (ray_int hs)
    (fun p => log p.val)]
  congr with t
  rw [tsum_eq_sum (s := primes ⌊exp t⌋₊) (fun p hp => by
    simp [ray, sub_nonneg, mt cutoff.mpr hp])]
  rw [g, theta, Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ray, Set.indicator_of_mem (Set.mem_Ici.mpr (sub_nonneg.mpr (cutoff.mp hp))),
    mul_assoc, ← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_exp]
  have e : -(s + 1) * (↑(log p.val) : ℂ) + -(s + 1) * (t - ↑(log p.val) : ℂ) = -s * t + ↑(-t) := by
    push_cast
    ring
  rw [e, Complex.exp_add]
  ring

theorem error_tendsto (h : Boundary m) : Tendsto (error m) atTop (𝓝 0) := by
  obtain ⟨F, hF, hS⟩ := h
  have hr {s : ℂ} (hs : 0 ≤ s.re) : 1 ≤ (s + 1).re := by simpa
  have hn {s : ℂ} (hs : 0 ≤ s.re) : s + 1 ≠ 0 :=
    Complex.ne_zero_of_re_pos (zero_lt_one.trans_le (hr hs))
  let L (s : ℂ) := (F (s + 1) - 1) / (s + 1)
  refine
    tendsto_of_slowDecrease (L := L) w.error_meas w.error_bound (fun _ => negative) ?_ ?_ w.slow
  · exact ((hF.comp' (continuousOn_id.add continuousOn_const) (fun _ hs => hr hs)).sub
      continuousOn_const).div (continuousOn_id.add continuousOn_const) (fun _ hs => hn hs)
  intro s hs
  have hp : 0 < (s + 1).re := zero_lt_one.trans_le (hr hs.le)
  -- Adding back the step function restores the pole 1 / s.
  have step (t : ℝ) : Complex.exp (-s * t) * error m t + ray s t =
      Complex.exp (-s * t) * g m t := by
    by_cases ht : 0 ≤ t
    · simp [error, ray, ht, mul_sub]
    · simp [error, ray, ht]
  have hint := laplace_integrable w.error_meas w.error_bound (fun _ => negative) hs
  apply add_right_cancel (b := 1 / s)
  rw [← integral_ray hs, ← integral_add hint (ray_int hs)]
  simp_rw [step]
  rw [laplace_g hp (hS (s + 1) (by simpa)), integral_ray hs, add_sub_cancel_right]
  unfold L
  have nz := hn hs.le
  have sn := Complex.ne_zero_of_re_pos hs
  field_simp
  ring

theorem theta_tendsto (h : Boundary m) : Tendsto (fun x => theta m x / x) atTop (𝓝 1) := by
  have hl := ((w.error_tendsto h).comp Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  simp [error, g, div_eq_mul_inv, Real.log_nonneg hx, Real.exp_neg,
    Real.exp_log (zero_lt_one.trans_le hx)]

end Weight

open OAI.NumberTheory.RankCircuits.PNT

/-- The boundary estimate in logarithmic coordinates, with the same cutoff as the
signed window theorem. The analytic argument uses both bounds on the weights. -/
public theorem weighted_cumulative_limit {m : Nat.Primes → ℝ} {C : ℝ}
    (hn : ∀ p, 0 ≤ m p) (hb : ∀ p, m p ≤ C) (h : Boundary m) :
    Tendsto (fun t => (∑ p ∈ primesLE t, m p * logp p) / exp t) atTop (𝓝 1) := by
  have w : Weight m C := ⟨hn, hb⟩
  refine ((w.theta_tendsto h).comp Real.tendsto_exp_atTop).congr fun t => ?_
  have cutoff : primes ⌊exp t⌋₊ = primesLE t := by
    ext p
    simp only [Weight.cutoff, mem_primesLE, logp]
  change theta m (exp t) / exp t = _
  simp only [theta, cutoff, logp]

end Tauberian

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
