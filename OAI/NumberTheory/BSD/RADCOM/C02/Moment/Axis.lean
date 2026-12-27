/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Pressure
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Error

/-!
# Axis test

The residual bound along a two-level axis controls the tilted length of a join.
The resulting agreement in the limit survives clipping the generator before the join.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Moment
open OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {F : Frame} {W : Web F} [Lat W] {A : F}

/-- Moving the lower corner by t isolates the call, with an exact nonnegative remainder. -/
private lemma corner (x z : W A) (t : ℝ) :
    dist (shift (z ⊓ shift x t) t) (z ⊔ shift x t) ^ 2 =
      dist x z ^ 2 - 4*t*(len (z ⊔ shift x t) - len (shift x t)) := by
  rw [dist_sq_shift, dist_inf_sup, dist_comm z, dist_sq_shift, len_shift]
  have h := len_val z (shift x t)
  rw [len_shift] at h
  linear_combination 2*t*h

namespace Pairing

variable {X Y : F → Plate} {V : Web F} [Lat V] [AllTight V] [AllTight W]
variable {D : ∀ A, Desk (X A) (Y A)} {t : Double X} {u : Double Y}
variable {pt : ∀ ⦃A⦄, X A → W A} {py : ∀ ⦃A⦄, Y A → V A}
variable (h : Pairing D t u pt py)
variable [DisplAPI.{1}] [RevalAPI.{1}] [ProductDisplAPI.{1}] [∀ A, (D A).Laws]
variable {f g : Tilt W} (e : f.Pair g)
include h e

variable {z : X A} (hz : (D A).Gen z) (x : ℝ → W A)
  (ax : ∀ t, ∃ a b, (D A).Align a b ∧ pt a = x t)
  (eq : ∀ t : ℝ, 0 < t → shift (0 ⊓ shift (x t) t) t = 0 ⊔ shift (x t) t)
include hz ax eq

/-- The original remainder is uniformly bounded because it vanishes at zero.
Only its nonnegativity is required for the tilted distance. -/
private lemma join_le :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t →
      len (f.see (pt z ⊔ shift (x t) t)) - len (pt z ⊔ shift (x t) t) ≤ C/t := by
  obtain ⟨K,k⟩ := h.residual_bound e hz
  refine ⟨(K + (2 * dist (pt z) 0)^2)/4, fun t tp => ?_⟩
  obtain ⟨a,b,p,pa⟩ := ax t
  have d := k p
  have l := h.len_tilt e p.gen
  rw [pa] at d l
  let U := shift (x t) t
  have bound : dist (shift (pt z ⊓ U) t) (pt z ⊔ U) ≤ 2 * dist (pt z) 0 := by
    refine (dist_triangle _ (0 ⊔ U) _).trans ?_
    rw [← eq t tp, dist_shift, eq t tp, dist_comm (0 ⊔ U), two_mul]
    exact add_le_add (dist_inf_right_le ..) (dist_sup_right_le ..)
  have lower := (sq_nonneg _).trans_eq (corner (f.see (x t)) (f.see (pt z)) t)
  have upper := pow_le_pow_left₀ dist_nonneg bound 2
  rw [← f.shift, ← f.sup, f.shift (x t), len_shift, l, Lat.rate_one] at lower
  unfold U at upper
  rw [corner, len_shift, Lat.rate_one] at upper
  field_simp
  linear_combination d + upper + lower

/-- Apply the bound to both tilts and use contractivity of joins to clip the input. -/
public theorem tilt_test :
    Tendsto (fun t => len (f.see (clip (pt z) (-t) t ⊔ shift (x t) t)) -
      len (clip (pt z) (-t) t ⊔ shift (x t) t)) atTop (𝓝 0) := by
  obtain ⟨C,c⟩ := h.join_le e hz x ax eq
  obtain ⟨B,b⟩ := h.join_le e.symm hz x ax eq
  let U t := shift (x t) t
  let w t := clip (pt z) (-t) t
  have lim := (bt_tight (pt z)).tendsto_clip
  have r := tendsto_iff_dist_tendsto_zero.mp lim
  have s := tendsto_iff_dist_tendsto_zero.mp (((f.continuous _).tendsto _).comp lim)
  have div (a : ℝ) := tendsto_const_nhds.div_atTop (a := a) (tendsto_id (α := ℝ))
  have hi := ((div C).add r).add s
  have lo := (((div B).add r).add s).neg
  simp only [add_zero, neg_zero] at hi lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with t tp
  all_goals
    have d := abs_len_sub (w t ⊔ U t) (pt z ⊔ U t)
    have j := abs_len_sub (f.see (w t ⊔ U t)) (f.see (pt z ⊔ U t))
    rw [Lat.rate_one, Real.sqrt_one, one_mul] at d j
    rw [f.sup, f.sup] at j
    have n := j.trans (dist_sup_right_le ..)
    rw [← f.sup, ← f.sup] at n
    dsimp only [id, Function.comp_apply]
    linarith only [abs_le.mp (d.trans (dist_sup_right_le ..)), abs_le.mp n, e (pt z ⊔ U t),
      b t tp, c t tp]

end Pairing
end OAI.NumberTheory.BSD.RADCOM.Moment
