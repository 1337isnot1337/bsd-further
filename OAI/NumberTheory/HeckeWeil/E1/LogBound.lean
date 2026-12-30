/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Log derivative difference in a disk
-/

@[expose] public section
noncomputable section

open Set Filter Topology
namespace OAI.NumberTheory.HeckeWeil.E1

open Complex Metric

/-- The logarithm normalized to vanish at the center has norm at most twice
the logarithmic growth bound on the closed disk of half the radius. -/
lemma log_ratio_bound {f : ℂ → ℂ} {a : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ f (ball a R)) (hn : ∀ w ∈ ball a R, f w ≠ 0)
    (hb : ∀ w ∈ ball a R, ‖f w‖ ≤ ‖f a‖ * Real.exp M) :
    ∃ F : ℂ → ℂ, (∀ w ∈ ball a R, HasDerivAt F (logDeriv f w) w) ∧
      (∀ w ∈ ball a R, ‖f w‖ = ‖f a‖ * Real.exp (F w).re) ∧
      ∀ w, 2 * dist w a ≤ R → ‖F w‖ ≤ 2 * M := by
  have ha := mem_ball_self (x := a) hR
  have hD : DifferentiableOn ℂ (logDeriv f) (ball a R) :=
    (hd.deriv isOpen_ball).div hd hn
  obtain ⟨F, h0, hF⟩ := hD.isExactOn_ball.with_val_at a 0
  have hf : DifferentiableOn ℂ F (ball a R) :=
    fun w hw => (hF w hw).differentiableAt.differentiableWithinAt
  have eq : EqOn (logDeriv f) (logDeriv (fun w => exp (F w))) (ball a R) := by
    intro w hw
    rw [logDeriv_apply (f := fun w => exp (F w)), ((hF w hw).cexp).deriv]
    field_simp
  obtain ⟨c, _, hc⟩ := (logDeriv_eqOn_iff hd hf.cexp isOpen_ball
    (convex_ball _ _).isPreconnected (fun _ _ => exp_ne_zero _) hn).mp eq
  have val (w) (hw : w ∈ ball a R) : ‖f w‖ = ‖f a‖ * Real.exp (F w).re := by
    rw [hc hw, hc ha]
    simp [norm_exp, h0]
  refine ⟨F, hF, val, fun w hw => ?_⟩
  have hre (x) (hx : x ∈ ball a R) : (F x).re ≤ M :=
    Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr (hn a ha))).mp
      ((val x hx).ge.trans (hb x hx)))
  have hmap : MapsTo (fun y => y + a) (ball (0 : ℂ) R) (ball a R) :=
    fun y hy => by simpa [mem_ball, dist_eq_norm] using hy
  rw [dist_eq_norm] at hw
  have h := borelCaratheodory_zero hM (hf.comp (by fun_prop) hmap)
    (fun y hy => hre _ (hmap hy)) hR (mem_ball_zero_iff.mpr
      (show ‖w - a‖ < R by linarith)) (by simp [h0])
  simp only [Function.comp_apply, sub_add_cancel] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  gcongr
  linarith

/-- Growth bound for oscillation of log derivative, in a zero-free disk. -/
lemma logDeriv_dist {f : ℂ → ℂ} {a z : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hd : DifferentiableOn ℂ f (ball a (4 * R))) (hn : ∀ w ∈ ball a (4 * R), f w ≠ 0)
    (hb : ∀ w ∈ ball a (4 * R), ‖f w‖ ≤ ‖f a‖ * Real.exp M)
    (hz : dist z a < R) :
    dist (logDeriv f z) (logDeriv f a) ≤ (4 * M / R ^ 2) * dist z a := by
  obtain ⟨F, hF, _, bound⟩ := log_ratio_bound (by positivity) hM hd hn hb
  have hf : DifferentiableOn ℂ F (ball a (4 * R)) :=
    fun w hw => (hF w hw).differentiableAt.differentiableWithinAt
  have half (w) (hw : w ∈ ball a (2 * R)) : ‖F w‖ ≤ 2 * M :=
    bound w (by linarith [mem_ball.mp hw])
  have sub : ball a R ⊆ ball a (4 * R) := ball_subset_ball (by linarith)
  -- Cauchy's second derivative estimate gives a Lipschitz bound for F' on the inner disk.
  have second (w) (hw : w ∈ ball a R) : ‖deriv (deriv F) w‖ ≤ 4 * M / R ^ 2 := by
    have hs : closedBall w R ⊆ ball a (2 * R) :=
      closedBall_subset_ball' (by linarith [mem_ball.mp hw])
    rw [← iteratedDeriv_one (f := F), ← iteratedDeriv_succ]
    calc
      _ ≤ (Nat.factorial 2 : ℝ) * (2 * M) / R ^ 2 :=
        norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR
          (hf.diffContOnCl_ball (hs.trans (ball_subset_ball (by linarith))))
          (fun y hy => half y (hs (sphere_subset_closedBall hy)))
      _ = _ := by norm_num [← mul_assoc]
  rw [← (hF z (sub hz)).deriv, ← (hF a (mem_ball_self (by positivity))).deriv,
    dist_eq_norm, dist_eq_norm]
  exact (convex_ball a R).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hf.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (sub hw)))
    second (mem_ball_self hR) hz

end OAI.NumberTheory.HeckeWeil.E1
