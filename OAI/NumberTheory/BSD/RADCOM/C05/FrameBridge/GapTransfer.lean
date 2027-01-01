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

/-- Pair the two cone sums. The two unused pairings are bounded below by
the inner products before grading. -/
theorem antipodal (x y : A.lane.U) :
    pair (G.p x) (G.p (-y)) + pair (G.p (-x)) (G.p y) + 2 * ⟪x, y⟫ ≤ G.m x * G.m y := by
  have a := G.pair_sum_le y (cadd (G.p x) (G.p (-x)))
  rw [mul_comm, ← m] at a
  have b := G.pair_ge (-x) (-y)
  rw [inner_neg_neg] at b
  linear_combination a + pair_cadd (G.p x) (G.p (-x)) (G.p y) +
    pair_cadd (G.p x) (G.p (-x)) (G.p (-y)) + b + G.pair_ge x y

/-- At the midpoint z the displacements x−z and −y−(−z) coincide.
Apply the four-point bound in both orientations. -/
theorem mid (x y : A.lane.U) :
    G.m ((2⁻¹ : ℝ) • (x + y)) ^ 2 ≤ 2 * (G.m x ^ 2 + G.m y ^ 2) := by
  let z := (2⁻¹ : ℝ) • (x + y)
  have step (x y z : A.lane.U) (h : z - x = -z - -y) :
      pair (G.p z) (G.p (-z)) + pair (G.p x) (G.p (-y)) -
        pair (G.p x) (G.p (-z)) - pair (G.p z) (G.p (-y)) ≤ ⟪z - x, -z - -y⟫ := by
    refine (four_point ..).trans ((mul_le_mul (G.dist_p ..) (G.dist_p ..)
      dist_nonneg dist_nonneg).trans_eq ?_)
    rw [dist_eq_norm, dist_eq_norm, h, ← sq, real_inner_self_eq_norm_sq]
  have a := step x y z (by unfold z; module)
  have b := step (-x) (-y) (-z) (by unfold z; module)
  simp only [neg_neg, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
    real_inner_self_eq_norm_sq, pair_comm (G.p (-z)) (G.p z)] at a b
  have p := G.pair_ge x (-y)
  have q := G.pair_ge (-x) y
  rw [inner_neg_right] at p
  rw [inner_neg_left] at q
  have t : G.m z ^ 2 ≤ G.m x * G.m z + G.m z * G.m y := by
    have e := G.m_sq z
    unfold defect at e
    linear_combination a + b + p + q + G.antipodal x z + G.antipodal z y + e
  change G.m z ^ 2 ≤ _
  linarith only [t, sq_nonneg (G.m z - G.m x - G.m y), sq_nonneg (G.m x - G.m y)]

/-- Each binary average halves the variance while the expected squared
midpoint magnitude grows by at most four. -/
theorem dyadic (k : ℕ) {E : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]
    {μ : Measure E} [Nice μ] [IsProbabilityMeasure μ]
    {f : E → A.lane.U} (hf : Pleasant f) :
    2 ^ k * G.m (avg μ f) ^ 2 ≤ 8 * (avg μ (fun x ↦ ‖f x‖ ^ 2) - ‖avg μ f‖ ^ 2) +
      (2 * 8 ^ k) * avg μ (fun x ↦ G.m (f x) ^ 2) := by
  induction k generalizing E with
  | zero =>
    have step (x : E) :
        G.m (avg μ f) ^ 2 ≤ 8 * ‖f x - avg μ f‖ ^ 2 + 2 * G.m (f x) ^ 2 := by
      have h := G.lip (f x) (avg μ f)
      rw [dist_eq_norm] at h
      nlinarith only [sq_le_sq.mpr (h.trans (le_abs_self _)),
        sq_nonneg (G.m (avg μ f) - 2 * G.m (f x))]
    have h := le_avg (μ := μ) (by fun_prop) step
    simp only [norm_sub_sq_real, avg_pull, real_inner_self_eq_norm_sq] at h
    linarith only [h]
  | succ k ih =>
    let g (x : E × E) := (2⁻¹ : ℝ) • (f x.1 + f x.2)
    have h := ih (μ := μ.prod μ) (f := g) (by unfold g; fun_prop)
    have b := avg_mono (μ := μ.prod μ) (by fun_prop) (by fun_prop)
      (fun x : E × E ↦ G.mid (f x.1) (f x.2))
    unfold g at h
    simp (disch := fun_prop) only [avg_prod (μ := μ) (ν := μ), norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹),
      norm_add_sq_real, mul_pow, avg_pull, real_inner_self_eq_norm_sq] at h b
    rw [← two_smul ℝ (avg μ f), inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h
    rw [pow_succ, pow_succ]
    linear_combination 2 * h + 4 * (8:ℝ) ^ k * b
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

/-- With the first power of two above 16 / (meanAbs² γ)², the resulting
Gaussian gap is of order γ⁶ for small γ. -/
public theorem transfer {γ : ℝ} (hγ : 0 < γ)
    : ∃ δ, 0 < δ ∧ ∀ {A : Data.{u}} (G : Grade A), γ ≤ 𝔼 z, G.m (A.lane.sign z) → δ ≤ G.gap := by
  let r := meanAbs ^ 2 * γ
  have hr : 0 < r := mul_pos (pow_pos meanAbs_pos _) hγ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (16 / r ^ 2) (by norm_num : (1:ℝ) < 2)
  have p := (div_lt_iff₀ (sq_pos_of_pos hr)).mp hk
  refine ⟨2 / 8 ^ k, by positivity, fun {A} G hG ↦ ?_⟩
  have hl : r ^ 2 ≤ 𝔼 z, (meanAbs ^ 2 * G.m (A.lane.sign z)) ^ 2 := by
    rw [← uniform_avg_real]
    refine le_trans ?_ (avg_sq_le (Pleasant.finite _))
    rw [uniform_avg_real, ← Finset.mul_expect]
    exact pow_le_pow_left₀ hr.le (mul_le_mul_of_nonneg_left hG (sq_nonneg _)) 2
  have cost (z : Signs (Fin A.r)) :
      2 ^ k * (meanAbs ^ 2 * G.m (A.lane.sign z)) ^ 2 ≤
        8 * avg (gauss _) (fun v ↦ ‖A.lane.slope (cond z v)‖ ^ 2) +
        (2 * 8 ^ k) * avg (gauss _) (fun v ↦ G.m (A.lane.slope (cond z v)) ^ 2) := by
    have h := G.dyadic k (μ := gauss _) (f := fun v ↦ A.lane.slope (cond z v)) (by fun_prop)
    rw [avg_cond_slope, G.smul (sq_nonneg _)] at h
    exact h.trans (add_le_add (by gcongr; exact sub_le_self _ (sq_nonneg _)) le_rfl)
  have h := Finset.expect_le_expect (s := Finset.univ) (fun z _ ↦ cost z)
  rw [← Finset.mul_expect, Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
    expect_cond (f := fun v ↦ ‖A.lane.slope v‖ ^ 2) (by fun_prop),
    expect_cond (f := fun v ↦ G.m (A.lane.slope v) ^ 2) (by fun_prop)] at h
  simp_rw [m_sq, avg_const_mul] at h
  rw [div_le_iff₀ (by positivity)]
  unfold gap
  linear_combination (h + 2 ^ k * hl + p.le + 8 * G.valid.lane.avg_slope_sq) / 4

end Grade
end OAI.NumberTheory.BSD.RADCOM.FrameBridge
