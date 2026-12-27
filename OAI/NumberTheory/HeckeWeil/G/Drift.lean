/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.G.Box

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Web Filter
open scoped unitInterval Topology

/-! # The quadratic growth coefficient -/

variable {F : Frame} {A B : F} {W : Web F} {x x' : W A}

@[simp] lemma zero_powPt (n : ℕ) : powPt (0 : W A) n = 0 := by
  induction n <;> simp [*, powPt_succ]

/-- Drift. In complete CAT webs this is the asymptotic distance rate of powers. -/
def drift (x x' : W A) : ℝ := √(coupling x x' x x' / 2)

lemma drift_nonneg (x x' : W A) : 0 ≤ drift x x' := Real.sqrt_nonneg _

lemma drift_comm (x x' : W A) : drift x x' = drift x' x := by
  unfold drift coupling
  rw [dist_comm, dist_comm x]

@[simp] lemma drift_self (x : W A) : drift x x = 0 := by simp [drift, coupling]

lemma center_iff_coupling : Center x ↔ coupling x 0 x 0 = 0 := by
  rw [Center, coupling, ten_zero, dist_origin, dist_origin]
  constructor <;> intro h <;> linarith

lemma Center.drift_zero (hx : Center x) : drift x 0 = 0 := by
  simp [drift, center_iff_coupling.mp hx]

lemma drift_ten_r (x x' : W A) (y : W B) : drift (x ⊗ᵍ y) (x' ⊗ᵍ y) = drift x x' := by
  unfold drift coupling
  rw [← W.dist_act (F.shuffle ..)]
  simp

lemma drift_ten_l (x : W A) (y y' : W B) : drift (x ⊗ᵍ y) (x ⊗ᵍ y') = drift y y' := by
  unfold drift coupling
  rw [← W.dist_act (F.shuffle ..)]
  simp

variable [CompleteCat W]

private lemma dist_sq_powPt (x x' : W A) (n : ℕ) :
    dist (powPt x n) (powPt x' n) ^ 2 =
      n * dist x x' ^ 2 + n * ((n : ℝ) - 1) * (coupling x x' x x' / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [powPt_succ, powPt_succ, dist_sq_ten, ih, coupling_comm _ _ (powPt x n), coupling_pow, Nat.cast_succ]
    ring

private lemma tendsto_sq (x x' : W A) :
    Tendsto (fun n => (dist (powPt x n) (powPt x' n) / n) ^ 2)
      atTop (𝓝 (coupling x x' x x' / 2)) := by
  let c := coupling x x' x x' / 2
  have : Tendsto (fun n : ℕ => c + (dist x x' ^ 2 - c) / n) atTop (𝓝 (c + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at this
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_pow, dist_sq_powPt]
  unfold c
  field_simp
  ring

lemma tendsto_drift (x x' : W A) :
    Tendsto (fun n => dist (powPt x n) (powPt x' n) / n) atTop (𝓝 (drift x x')) :=
  (tendsto_sq x x').sqrt.congr fun n => Real.sqrt_sq (by positivity)

lemma drift_sq (x x' : W A) : drift x x' ^ 2 = coupling x x' x x' / 2 :=
  tendsto_nhds_unique ((tendsto_drift x x').pow 2) (tendsto_sq x x')

lemma dist_sq_pow (x x' : W A) (n : ℕ) :
    dist (powPt x n) (powPt x' n) ^ 2 =
      n * dist x x' ^ 2 + n * ((n : ℝ) - 1) * drift x x' ^ 2 := by
  rw [drift_sq, dist_sq_powPt]

lemma coupling_bound (x x' : W A) (y y' : W B) :
    |coupling x x' y y'| ≤ 2 * drift x x' * dist y y' := by
  apply ge_of_tendsto (((tendsto_drift x x').const_mul 2).mul_const (dist y y'))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have a := abs_coupling_le (powPt x n) (powPt x' n) y y'
  rw [coupling_pow, abs_mul, Nat.abs_cast] at a
  field_simp
  linarith

lemma drift_triangle (x y z : W A) : drift x z ≤ drift x y + drift y z := by
  refine le_of_tendsto_of_tendsto' (tendsto_drift ..)
    ((tendsto_drift ..).add (tendsto_drift ..)) fun n => ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (by positivity)

lemma drift_ten_le (x x' : W A) (y y' : W B) :
    drift (x ⊗ᵍ y) (x' ⊗ᵍ y') ≤ drift x x' + drift y y' := by
  simpa [drift_ten_l, drift_ten_r] using drift_triangle (x ⊗ᵍ y) (x' ⊗ᵍ y) (x' ⊗ᵍ y')

end OAI.NumberTheory.HeckeWeil.G
