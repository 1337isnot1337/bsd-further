/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.E1.Zeros
public import OAI.NumberTheory.HeckeWeil.E1.LogBound
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Difference form of Hadamard's formula, for roots in a strip
-/

@[expose] public section
noncomputable section

open Set Filter Topology
namespace OAI.NumberTheory.HeckeWeil.E1

open Complex Metric

/-- Little-oh of quadratic exponential, global form. -/
def SmallGrowth (f : ℂ → ℂ) := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z, ‖f z‖ ≤ Real.exp (C + ε * ‖z‖ ^ 2)

variable {f : ℂ → ℂ}

lemma SmallGrowth.disk (h : SmallGrowth f) {a} (ha : f a ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ z ∈ sphere a (8 * R), ‖f z‖ ≤ ‖f a‖ * Real.exp (δ * R ^ 2) := by
  obtain ⟨C, hC⟩ := h (δ / 162) (by positivity)
  have ha' : 0 < ‖f a‖ := norm_pos_iff.mpr ha
  filter_upwards [eventually_ge_atTop ‖a‖, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2 * (C - Real.log ‖f a‖) / δ)] with R hr h1 hc z hz
  rw [mem_sphere] at hz
  have hu : ‖z‖ ≤ 9 * R := by
    have := dist_triangle z a 0; rw [hz, dist_zero_right, dist_zero_right] at this; linarith
  apply (hC z).trans
  rw [← Real.exp_log ha', ← Real.exp_add, Real.exp_le_exp]
  have : ‖z‖ ^ 2 ≤ (9 * R) ^ 2 := by gcongr
  rw [div_le_iff₀ hδ] at hc
  nlinarith [show δ * R ≤ δ * R ^ 2 by gcongr; nlinarith]

namespace Entire

/-- On the outer circle each root factor is at least as large in norm
as at the center. Freeze those factors there and use the maximum principle. -/
lemma factor_bound (hf : Entire f) {a w : ℂ} {R r C : ℝ} (hr : 0 < r) (h : 2 * R ≤ r)
    {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (bound : ∀ z ∈ sphere a r, ‖(∏ u ∈ hf.disk a R, (z - u.val)) * g z‖ ≤ C)
    (hw : w ∈ ball a r) : ‖(∏ u ∈ hf.disk a R, (a - u.val)) * g w‖ ≤ C := by
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hg.const_mul _).diffContOnCl
    ?_ (subset_closure hw)
  rw [frontier_ball _ hr.ne']
  intro z hz
  refine le_trans ?_ (bound z hz)
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simp only [norm_prod, ← dist_eq_norm]
  refine Finset.prod_le_prod₀ (fun _ _ => dist_nonneg) fun u hu => ?_
  rw [dist_comm a]
  linarith only [h, hf.mem_disk.mp hu, mem_sphere.mp hz, dist_triangle z u.val a]

/-- Formula for a difference of log derivatives by contributions from the roots,
with disk cutoff going to infinity. -/
lemma approx (hf : Entire f) (hs : SmallGrowth f) {a b : ℂ} (ha : f a ≠ 0) (hb : f b ≠ 0) :
    Tendsto (fun R : ℝ =>
      ∑ r ∈ hf.disk a (4 * R), ((a - r.val)⁻¹ - (b - r.val)⁻¹))
    atTop (𝓝 (logDeriv f a - logDeriv f b)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε / (4 * (dist b a + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hs.disk ha hδ, eventually_gt_atTop (dist b a)] with R hh hz
  have hR : 0 < R := dist_nonneg.trans_lt hz
  obtain ⟨g, hg, eq, hn⟩ := hf.factor_disk a (4 * R)
  let s := hf.disk a (4 * R)
  let P := fun z => ∏ r ∈ s, (z - r.val)
  change ∀ z, f z = P z * g z at eq
  have hp : 0 < ‖P a‖ := by
    rw [eq] at ha
    exact norm_pos_iff.mpr (left_ne_zero_of_mul ha)
  have hg' (w) (hw : w ∈ ball a (4 * R)) : ‖g w‖ ≤ ‖g a‖ * Real.exp (δ * R ^ 2) := by
    rw [← mul_le_mul_iff_right₀ hp, ← norm_mul, ← mul_assoc, ← norm_mul, ← eq a]
    exact hf.factor_bound (r := 8 * R) (by positivity) (by linarith) hg.diff
      (fun z hz => (eq z) ▸ hh z hz) (ball_subset_ball (by linarith) hw)
  -- So the g contribution to the difference of log derivatives is negligible.
  have key := logDeriv_dist hR (by positivity) hg.diff.differentiableOn hn hg' hz
  have hd (z) (hz : f z ≠ 0) :
      logDeriv f z = (∑ r ∈ s, (z - r.val)⁻¹) + logDeriv g z := by
    rw [eq] at hz
    calc
      _ = logDeriv P z + logDeriv g z :=
        (congrArg (fun h => logDeriv h z) (funext eq)).trans
          (logDeriv_mul z (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)
            (by unfold P; fun_prop) (hg.diff z))
      _ = _ := by
        unfold P
        rw [logDeriv_fun_prod (f := fun (r : Root f) z => z - r.val)
          (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hz)) (by intros; fun_prop)]
        simp [logDeriv_apply]
  rw [hd a ha, hd b hb, Finset.sum_sub_distrib, dist_eq_norm]
  rw [dist_eq_norm] at key
  apply lt_of_le_of_lt (le_trans _ key)
  · unfold δ; field_simp; nlinarith
  · apply le_of_eq; congr 1; abel

end Entire

end OAI.NumberTheory.HeckeWeil.E1
