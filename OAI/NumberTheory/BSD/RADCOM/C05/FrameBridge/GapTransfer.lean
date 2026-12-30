/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Grade
public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.LaneMoment
import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Signs
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Layer

/-!
# The sign gap survives Gaussianization
-/

noncomputable section
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy
  Gauss PermCharge
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

universe u
namespace OAI.NumberTheory.BSD.RADCOM.FrameBridge

namespace Grade

variable {A : Data.{u}} (G : Grade A)

/-- Twice the midpoint magnitude. -/
@[expose]
public def m (v : A.lane.U) := size (cadd (G.p v) (G.p (-v)))

public theorem m_nonneg (v) : 0 ≤ G.m v := size_nonneg _

public theorem size_p (u) : size (G.p u) = ‖u‖ := (G.c.size_gradeF _).trans (G.valid.size_p _)

theorem dist_p (u v) : dist (G.p u) (G.p v) ≤ dist u v :=
  (G.c.dist_gradeF_le ..).trans_eq (G.valid.dist_p ..)

public theorem pair_sum_le (u) (x) : pair x (G.p u) + pair x (G.p (-u)) ≤ G.m u * size x := by
  rw [pair_comm, pair_comm x]
  exact (pair_cadd ..).trans (pair_le ..)

theorem m_sq (v) : G.m v ^ 2 = 2 * G.defect v := by
  rw [m, defect, size_sq_cadd, size_p, size_p, norm_neg]
  ring

theorem lip (u v) : |G.m u - G.m v| ≤ 2 * dist u v := by
  refine (abs_size_sub ..).trans ((dist_cadd_le ..).trans ?_)
  exact (add_le_add (G.dist_p ..) (G.dist_p ..)).trans_eq (by rw [dist_neg_neg, two_mul])

@[local fun_prop]
theorem pleasant : Pleasant G.m := by
  apply Pleasant.of_lipschitz (C := 2)
  exact LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [Real.dist_eq] using G.lip u v

theorem smul {a : ℝ} (ha : 0 ≤ a) (u) : G.m (a • u) = a * G.m u := by
  unfold m p
  rw [← smul_neg, A.p_smul ha, A.p_smul ha, G.c.gradeF_dil, G.c.gradeF_dil, ← dil_cadd, size_dil ha]

theorem pair_ge (u v) : ⟪u, v⟫ ≤ pair (G.p u) (G.p v) := by
  have h := sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr (G.dist_p u v)
  rw [dist_sq_eq, size_p, size_p, dist_eq_norm, norm_sub_sq_real] at h
  linarith

/-- The extra pairing created by grading. -/
def excess (z w : A.lane.U) : ℝ := pair (G.p z) (G.p w) - ⟪z, w⟫

/-- Move the second argument parallel to `u - z`. The four-point bound before grading
is exact on parallel vectors, so only the defect in direction `u` costs anything. -/
theorem advance (z w u : A.lane.U) :
    G.excess z w ≤ G.excess z (w + (u - z)) + G.m u * ‖w‖ := by
  let y := w + (u - z)
  have hd : dist w y = dist z u := by simp [y, dist_eq_norm, norm_sub_rev z]
  have h := (four_point (G.p z) (G.p u) (G.p w) (G.p y)).trans
    (mul_le_mul (G.dist_p ..) (G.dist_p ..) dist_nonneg dist_nonneg)
  have e : dist z u * dist w y = ⟪z - u, w - y⟫ := by
    rw [hd, dist_eq_norm, ← sq, ← real_inner_self_eq_norm_sq, show w - y = z - u by simp [y]]
  rw [e, inner_sub_left, inner_sub_right, inner_sub_right] at h
  have b := G.pair_sum_le u (G.p w)
  rw [G.size_p, pair_comm (G.p w)] at b
  have a := G.pair_ge w (-u)
  rw [inner_neg_right, real_inner_comm] at a
  unfold excess
  linarith only [a, b, h, G.pair_ge u y]

/-- For `2N` steps, use `u = 2 f` and average the bound at each step. The expected
increment is `z = avg μ f`, bringing `-N z` to `N z`. A quadratic bound with moving
center absorbs the variance and the one-step cost without changing the sample space. -/
theorem jensen {E : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]
    {μ : Measure E} [Nice μ] [IsProbabilityMeasure μ]
    {f : E → A.lane.U} (hf : Pleasant f) {N : ℕ} (hN : 0 < (N : ℝ)) :
    N * G.m (avg μ f) ^ 2 ≤ 24 * avg μ (fun x ↦ ‖f x‖ ^ 2) +
      (2 * N ^ 3 * (4 + N)) * avg μ (fun x ↦ G.m (f x) ^ 2) := by
  let z := avg μ f
  let v := avg μ (fun x ↦ ‖f x‖ ^ 2)
  let r := avg μ (fun x ↦ G.m (f x) ^ 2)
  let M : ℝ := N
  let cost := 12 * M * v + M ^ 4 * (4 + M) * r
  change 0 < M at hN
  have hv : 0 ≤ v := avg_nonneg (by fun_prop) (fun _ ↦ sq_nonneg _)
  have bound (n : ℕ) (hn : (n : ℝ) ≤ 2 * M) (w : A.lane.U) :
      2 * M ^ 2 * G.excess z w ≤ (M + n) * ‖w - (M - n) • z‖ ^ 2 + n * cost := by
    induction n generalizing w with
    | zero =>
      have p := pair_le (G.p z) (G.p w)
      rw [G.size_p, G.size_p] at p
      simp only [Nat.cast_zero, add_zero, sub_zero, zero_mul, excess, norm_sub_sq_real,
        norm_smul, Real.norm_of_nonneg hN.le, real_inner_smul_right, real_inner_comm w z]
      linear_combination 2 * M ^ 2 * p + M * sq_nonneg (‖w‖ - M * ‖z‖)
    | succ n ih =>
      rw [Nat.cast_succ] at hn ⊢
      let c := M - (n + 1)
      let y := w - c • z
      have hw : ‖w‖ ≤ ‖y‖ + M * ‖z‖ := by
        have a : |c| ≤ M := by
          rw [abs_le]
          unfold c
          constructor <;> linarith
        apply (norm_le_norm_sub_add w (c • z)).trans
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
      -- The centered argument moves by twice the centered sample. The extra
      -- quadratic terms pay for the defect by Young’s inequality.
      have step (x : E) :
          2 * M ^ 2 * G.excess z w ≤ (M + n) * ‖y + (2 : ℝ) • (f x - z)‖ ^ 2 + n * cost +
            (‖y‖ ^ 2 + 4 * M * ‖z‖ ^ 2 + M ^ 4 * (4 + M) * G.m (f x) ^ 2) := by
        have a := G.advance z w ((2 : ℝ) • f x)
        rw [G.smul zero_le_two] at a
        have b := ih (by linarith) (w + ((2 : ℝ) • f x - z))
        rw [show w + ((2 : ℝ) • f x - z) - (M - n) • z = y + (2 : ℝ) • (f x - z) by
          unfold y c; module] at b
        have p := G.m_nonneg (f x)
        linear_combination 2 * M ^ 2 * a + b + 4 * M ^ 2 * G.m (f x) * hw +
          sq_nonneg (‖y‖ - 2 * M ^ 2 * G.m (f x)) +
          M * sq_nonneg (2 * ‖z‖ - M ^ 2 * G.m (f x))
      have h := le_avg (μ := μ) (by fun_prop) step
      simp only [norm_add_sq_real, norm_smul, Real.norm_of_nonneg zero_le_two,
        mul_pow, norm_sub_sq_real, avg_pull] at h
      rw [show avg μ f = z from rfl, real_inner_self_eq_norm_sq, sub_self, smul_zero,
        inner_zero_right] at h
      have hn' : (n : ℝ) ≤ 2 * M := by linarith
      change _ ≤ (M + (n + 1)) * ‖y‖ ^ 2 + (n + 1) * cost
      unfold cost at *
      linear_combination h + 4 * v * hn' + 4 * (n : ℝ) * sq_nonneg ‖z‖
  have endpt := bound (2 * N) (by simp [M]) (M • -z)
  rw [excess, p, p, A.p_smul hN.le, G.c.gradeF_dil, pair_dil_right hN.le,
    real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq] at endpt
  rw [Nat.cast_mul, Nat.cast_ofNat, show M • -z - (M - 2 * N) • z = 0 by unfold M; module,
    norm_zero] at endpt
  rw [G.m_sq, defect]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hN)
  unfold cost at endpt
  unfold p
  linear_combination endpt

/-! Sign coupling -/

open scoped Gauss.SignMetric

section

variable {r : ℕ}
local notation "H" => (Fin r → ℝ)
local notation "S" => (Fin r → ZMod 2)

def cond (z : S × S) (v : H × H) : H × H := (signed z.1 v.1, signed z.2 v.2)

@[local fun_prop]
theorem pleasant_cond (z : S × S) : Pleasant (cond z) := by unfold cond; fun_prop

theorem expect_cond {f : H × H → ℝ} (hf : Pleasant f)
    : 𝔼 z : S × S, avg (gauss _) (fun v ↦ f (cond z v)) = avg (gauss _) f := by
  rw [← uniform_avg_real, uniform_prod, avg_prod (Pleasant.finite _), gauss_fubini hf,
    ← avg_signed_comp (by fun_prop)]
  apply avg_congr
  intro u
  simp_rw [gauss_fubini (hf.comp (pleasant_cond (u,_)))]
  rw [avg_comm (by unfold cond; fun_prop)]
  apply avg_congr
  intro x
  exact avg_signed_comp (f := fun y ↦ f (signed u x, y)) (by fun_prop)

end

attribute [local fun_prop] pleasant_cond

theorem avg_cond_slope (A : Data.{u}) (z : Signs (Fin A.r))
    : avg (gauss _) (fun v ↦ A.lane.slope (cond z v)) = meanAbs ^ 2 • A.lane.sign z := by
  have hs : A.lane.sign z = A.lane.pack (A.lane.cBi (signVec z.1) (signVec z.2)) :=
    congrArg A.lane.pack (A.lane.center_raw (signVec z.1, signVec z.2))
  rw [gauss_fubini (by fun_prop), hs]
  change avg _ (fun x ↦ avg _ (fun y ↦ A.lane.pack (A.lane.cBi (signed z.1 x) (signed z.2 y)))) = _
  simp only [avg_pull, avg_signed, map_smul, LinearMap.smul_apply, sq, mul_smul]

/-- A quantitative comparison of the sign gap and the Gaussian gap. -/
theorem sign_cost {N : ℕ} (hN : 0 < (N : ℝ)) :
    N * (𝔼 z, (meanAbs ^ 2 * G.m (A.lane.sign z)) ^ 2) ≤
      24 + (2 * N ^ 3 * (4 + N)) * (2 * G.gap) := by
  let k := 2 * (N : ℝ) ^ 3 * (4 + N)
  rw [Finset.mul_expect]
  calc
    _ ≤ 𝔼 z : Signs (Fin A.r),
        (24 * avg (gauss _) (fun v ↦ ‖A.lane.slope (cond z v)‖ ^ 2) +
          k * avg (gauss _) (fun v ↦ G.m (A.lane.slope (cond z v)) ^ 2)) := by
      refine Finset.expect_le_expect (fun z _ ↦ ?_)
      have hz := G.jensen (μ := gauss _) (f := fun v ↦ A.lane.slope (cond z v)) (by fun_prop) hN
      rwa [avg_cond_slope, G.smul (sq_nonneg _)] at hz
    _ ≤ _ := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
        expect_cond (f := fun v ↦ ‖A.lane.slope v‖ ^ 2) (by fun_prop),
        expect_cond (f := fun v ↦ G.m (A.lane.slope v) ^ 2) (by fun_prop)]
      simp_rw [m_sq]
      rw [avg_const_mul]
      apply add_le_add _ le_rfl
      exact mul_le_of_le_one_right (by norm_num) G.valid.lane.avg_slope_sq

/-- A gap for signs implies a gap for Gaussians, uniformly.
Taking `N` just above `48 / (meanAbs ^ 2 * γ) ^ 2` gives a gap `6 / (N ^ 3 * (4 + N))`. -/
public theorem transfer {γ : ℝ} (hγ : 0 < γ)
    : ∃ δ, 0 < δ ∧ ∀ {A : Data.{u}} (G : Grade A), γ ≤ 𝔼 z, G.m (A.lane.sign z) → δ ≤ G.gap := by
  set r := meanAbs ^ 2 * γ
  have hr : 0 < r := mul_pos (pow_pos meanAbs_pos _) hγ
  let N := ⌊48 / r ^ 2⌋₊ + 1
  have hn : 48 / r ^ 2 < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one (48 / r ^ 2)
  have hN : 0 < (N : ℝ) := lt_trans (by positivity) hn
  have p := (div_lt_iff₀ (sq_pos_of_pos hr)).mp hn
  refine ⟨6 / ((N : ℝ) ^ 3 * (4 + N)), by positivity, fun {A} G hG ↦ ?_⟩
  have hl : r ^ 2 ≤ 𝔼 z, (meanAbs ^ 2 * G.m (A.lane.sign z)) ^ 2 := by
    rw [← uniform_avg_real]
    refine le_trans ?_ (avg_sq_le (Pleasant.finite _))
    rw [uniform_avg_real, ← Finset.mul_expect]
    exact pow_le_pow_left₀ hr.le (mul_le_mul_of_nonneg_left hG (sq_nonneg _)) 2
  rw [div_le_iff₀ (by positivity)]
  linear_combination (G.sign_cost hN + (N : ℝ) * hl + p.le) / 4

end Grade
end OAI.NumberTheory.BSD.RADCOM.FrameBridge
