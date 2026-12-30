/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Covariance

/-!

# Test penalties

The finite-sample constraints; their expected infinitesimal cost.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

variable {l : ℕ}

namespace Fast
variable {X E F G : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem cont_bilin (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    {x : X → E} {y : X → F} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun u => B (x u) (y u)) :=
  (((LinearMap.toContinuousLinearMap.toLinearMap.comp B)
    |>.continuous_of_finiteDimensional).comp hx).clm_apply hy

theorem cont_quad (q : QuadraticMap ℝ E G) : Continuous (fun x => q x) := by
  simpa only [associated_self] using cont_bilin q.associated continuous_id' continuous_id'

end Fast

attribute [local fun_prop] Fast.cont_quad Fast.cont_bilin

abbrev Test (l : ℕ) := Bool × Bool × Param l × Param l

section

variable {A : Arena κ} {m : ℕ}

namespace Shape
variable (p : Shape A m)

def entry (w : Col m l) (a b : Fin l) := p.cxy (w.1 a) (w.2 b)

theorem c_eval_le (w : Col m l) (s) :
    ‖p.c (eval w s)‖ ≤ ∑ a, ∑ b, |s.1 a| * (|s.2 b| * ‖p.entry w a b‖) := by
  rw [c_xy, eval]
  rw [map_sum p.cxy, LinearMap.sum_apply]
  simp only [map_sum, map_smul, LinearMap.smul_apply]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun a _ => ?_
  apply (norm_sum_le ..).trans
  exact Finset.sum_le_sum fun _ _ => by simp [entry, norm_smul, mul_left_comm]

/-- Push columns to original domain. -/
def send (w : Col m l) : Col A.r l := (fun a => p.x (w.1 a), fun b => p.y (w.2 b))

theorem eval_send (w : Col m l) (s) :
    eval (p.send w) s = p.L (eval w s) := by
  simp [eval, L_apply, send]

@[fun_prop] theorem cont_err (i j) :
    Continuous (fun z : Param m × Param m => p.err i j z.1 z.2) := by
  simp only [err_formula]
  fun_prop

end Shape

namespace Plan
variable (p : Plan A m)

def cost (α : ℝ) (q : Test l) (w : Col m l) : ℝ :=
  let (i,j,s,t) := q
  |p.err i j (eval w s) (eval w t)| +
    |p.H i j (eval w s) (eval w t) - targetCov κ α i j s t| +
    dist (p.G i (eval w s)) (p.center i (eval w s)) ^ 2

theorem cost_nn (α) (q : Test l) (w) : 0 ≤ p.cost α q w := by
  rcases q with ⟨_,_,_,_⟩
  simp only [cost]
  positivity

theorem cost_send (α) (q : Test l) (w) :
    (Plan.init A p.h).cost α q (p.send w) = p.cost α q w := by
  rcases q with ⟨_,_,_,_⟩
  simp only [cost, p.toShape.eval_send]
  rfl

@[fun_prop] theorem cont_H (i j) :
    Continuous (fun z : Param m × Param m => p.H i j z.1 z.2) := by
  unfold H
  fun_prop

variable [A.Valid]

@[fun_prop] theorem ple_cost (α) (q : Test l) :
    Pleasant (p.cost α q) := by
  unfold cost
  fun_prop

@[fun_prop] theorem cont_cost (α) (q : Test l) :
    Continuous (p.cost α q) := by
  unfold cost center
  fun_prop

theorem eval_E (s : Param l) :
    avg (gauss _) (fun w => A.env (p.L (eval w s))) = (p.sizeAt s).E :=
  avg_eval s (fun z => A.env (p.L z))

theorem eval_err (hs : A.Sound) (i j) (s t : Param l) :
    avg (gauss _) (fun w => |p.err i j (eval w s) (eval w t)|) ≤
      (p.sizeAt (s.1,t.2)).E + (p.sizeAt (t.1,s.2)).E := by
  rw [← p.eval_E, ← p.eval_E, ← avg_add]
  exact amono _ fun w => p.sound hs i j (eval w s) (eval w t)

end Plan
end

variable {A : ℕ → Arena κ} {u : Line} {m : ℕ → ℕ}
  {p : Plans A m} {α : ℝ}

namespace Ready
variable [∀ n, (A n).Valid] (h : Ready u p)
include h

theorem err (i j) (s t : Param l) :
    u.g (fun n => avg (gauss _) (fun w => |(p n).err i j (eval w s) (eval w t)|)) ≺ 1 := by
  have he (v : Param l) : u.g (fun n => ((p n).sizeAt v).E) ≺ 1 :=
    h.resize_E (rad_nn _) (rad_nn _)
  apply u.small (fun _ => ann _ fun _ => abs_nonneg _)
  gtrop u [h.sound.mono (fun n hs => (p n).eval_err hs i j s t),
    he (s.1,t.2), he (t.1,s.2)]

theorem cost (q : Test l) :
    u.g (fun n => avg (gauss _) ((p n).cost (p.alpha u) q)) ≺ 1 := by
  rcases q with ⟨i,j,a,b⟩
  have ho : u.g (fun n => ((p n).sizeAt a).residual i) ≺ 1 :=
    h.resize_residual _ _ i
  unfold Plan.cost
  gtrop u [h.err i j a b, h.cov i j a b, ho]
    with [avg_pull, Plan.eval_residual]

end Ready

end OAI.NumberTheory.BSD.RADCOM.Frames
