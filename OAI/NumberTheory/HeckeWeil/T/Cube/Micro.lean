/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Cube.Grid
public import OAI.NumberTheory.Transcendence.Schanuel.Cube.Scaffold
import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Finset CAT
open scoped Classical BigOperators

variable {ι X : Type} [Fintype ι] [MetricSpace X]

/-- A coarse lower bound on all distances yields sharp lower estimates
in mean on the one-step stencil, by telescoping a norming functional. -/
lemma lower_dist (v : ι → E) {m n : ℕ} (hn : 0 < n) (hm : n ≤ 2 * m)
    (g : Mesh ι X) {C : ℝ} (hd : ∀ x ∈ box ι m, ∀ y ∈ box ι m,
      dist (pos v n x) (pos v n y) ≤ dist (g x) (g y) + C) (i j : ι) :
    dist (v i) (v j) - 8 * C ≤
      𝔼 x ∈ grid ι m, (n : ℝ) * dist (stencil g x i) (stencil g x j) := by
  obtain ⟨L, hl, he⟩ := exists_dual_vector'' ℝ (v i - v j)
  let a x := L (pos v n x)
  let D := box ι m
  have ne : D.Nonempty := ⟨_, zero_box _⟩
  let f x := D.inf' ne (fun y => dist (g x) (g y) + a y)
  have bound x (hx : x ∈ D) : |a x - f x| ≤ C := by
    have hc := hd x hx x hx
    rw [dist_self, dist_self] at hc
    have h : a x - C ≤ f x := by
      refine le_inf' _ _ fun y hy => ?_
      have e : a x - a y ≤ dist (pos v n x) (pos v n y) := by
        unfold a
        rw [← map_sub, dist_eq_norm]
        exact (le_abs_self _).trans ((L.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hl))
      linarith only [e, hd x hx y hy]
    have l : f x ≤ a x := by simpa using inf'_le (f := fun y => dist (g x) (g y) + a y) hx
    exact abs_le.mpr (by constructor <;> linarith)
  have deriv k : |(𝔼 x ∈ grid ι m, (n : ℝ) * (f (x + step k 1) - f x)) - L (v k)| ≤ 4 * C := by
    rw [← expect_const (grid_nonempty (ι := ι) (show 0 < m by omega)) (L _),
      ← expect_sub_distrib]
    refine Eq.trans_le ?_ (expect_derivative_bound (by omega) hm k bound)
    congr 1
    refine expect_congr rfl fun x _ => ?_
    unfold a
    rw [pos_add, pos_step, map_add, map_smul, smul_eq_mul, Nat.cast_one]
    linear_combination L (v k) * (mul_one_div_cancel (show (n : ℝ) ≠ 0 by positivity))
  have h x : f (x + step i 1) ≤ dist (stencil g x i) (stencil g x j) + f (x + step j 1) := by
    obtain ⟨y, hy, eq⟩ := exists_mem_eq_inf' ne (fun y => dist (stencil g x j) (g y) + a y)
    change f (x + step j 1) = _ at eq
    rw [eq]
    exact (inf'_le _ hy).trans (by rw [← add_assoc]; exact add_le_add_left (dist_triangle ..) _)
  have av := expect_le_expect (s := grid ι m) (fun x _ => show
    (n : ℝ) * (f (x + step i 1) - f x) ≤ (n : ℝ) * dist (stencil g x i) (stencil g x j) +
      (n : ℝ) * (f (x + step j 1) - f x) by linear_combination (n : ℝ) * h x)
  rw [expect_add_distrib] at av
  change L (v i - v j) = ‖v i - v j‖ at he
  rw [dist_eq_norm, ← he, map_sub]
  linarith only [av, (abs_le.mp (deriv i)).1, (abs_le.mp (deriv j)).2]

omit [Fintype ι] in
lemma mean_close {s : Finset ι} (hs : s.Nonempty) {Y : ι → X} {g x : X}
    {δ C : ℝ} (h : Mean s δ Y g) (hn : 0 ≤ δ)
    (close : ∀ i ∈ s, dist x (Y i) ≤ C) : dist g x ≤ 2 * C + 2 * δ := by
  have ⟨i, hi⟩ := hs
  have hc := dist_nonneg.trans (close i hi)
  have he := (h x).trans (add_le_add_left
    (expect_le hs (fun j hj => pow_le_pow_left₀ dist_nonneg (close j hj) 2)) _)
  obtain ⟨j, hj, h'⟩ := exists_le_of_expect_le hs he
  refine (dist_triangle_right g x (Y j)).trans ?_
  have h1 := le_of_sq_le_sq (h'.trans (show C ^ 2 + δ ^ 2 ≤ (C + δ) ^ 2 by nlinarith)) (by positivity)
  linarith only [h1, close j hj, hn]

end OAI.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid
