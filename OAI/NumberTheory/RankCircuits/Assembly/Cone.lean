/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Param

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology

namespace Param

/-- Align to the vertical line in direction `a`: use the frame where it is the
horizontal coordinate, and take diagonal with the same detector coefficient. -/
private def view (q : Param) (a : ℝ) := (q.shear (-a)).row.pull SPD.swapXY

private def align (q : Param) (a : ℝ) : Param :=
  ⟨(view q a).logV,(view q a).logH,a,q.c⟩

variable {r : ℝ}

theorem step_add (r : ℝ) (p : Param) (s t : ℝ) :
    step r (step r p s) t = step r p (s+t) := by
  ext <;> simp [step] <;> cash

theorem L_step (r : ℝ) (p : Param) (t : ℝ) :
    L r (step r p t) = L r p * exp (b r * t) := by
  unfold L step
  rw [mul_assoc (r*p.θ^2), ← exp_add]
  congr 2
  dsimp; cash unfold [b]

-- For reciprocal shear t, completing the square isolates the loss from misalignment.
private theorem L_align (r : ℝ) (q : Param) {t : ℝ} (ht : t ≠ 0) :
    L r (align q t⁻¹) * (q.row.mat.det + (q.row.mat 0 0 * t - q.row.mat 0 1) ^ 2) =
      J r q * q.row.mat.det := by
  rw [L, align, exp_add, view, SPD.exp_logH, SPD.mat_swap, J]
  simp [row, shear, SPD.mat_hv, Matrix.det_fin_two]
  field_simp
  ring

private theorem exists_align (q : Param) {H w : ℝ} (hh : H < J r q * w) :
    ∃ a ≠ 0, H < L r (align q a) * w := by
  let M := q.row.mat
  have hd : 0 < M.det := q.row.det_pos
  -- The square vanishes at M₀₁ / M₀₀. Strict slack lets us avoid t = 0 even when M₀₁ = 0.
  let f (t : ℝ) := H * (M.det + (M 0 0 * t - M 0 1) ^ 2)
  have h : f (M 0 1 / M 0 0) < J r q * w * M.det := by
    have h₀ : 0 < M 0 0 := q.row.posDef.diag_pos
    unfold f
    rw [mul_div_cancel₀ _ h₀.ne', sub_self, zero_pow (by decide), add_zero]
    exact mul_lt_mul_of_pos_right hh hd
  have hf : Continuous f := by
    unfold f
    fun_prop
  obtain ⟨t, ht, hl⟩ := (dense_compl_singleton (0 : ℝ)).exists_mem_open
    (isOpen_lt hf continuous_const) ⟨_, h⟩
  have hz : t ≠ 0 := ht
  refine ⟨t⁻¹, inv_ne_zero hz, ?_⟩
  have hpos : 0 < M.det + (M 0 0 * t - M 0 1) ^ 2 := by positivity
  apply (mul_lt_mul_iff_left₀ hpos).mp
  rw [mul_right_comm (L ..), L_align r q hz, mul_right_comm (J ..)]
  exact hl

private theorem dsq_align (hr : 0 < r) (q : Param) (a : ℝ) :
    ∃ C : ℝ, ∀ u ≥ (0:ℝ), dsq r q (step r (align q a) u) ≤ b r * u^2 + C := by
  let s := view q a
  refine ⟨2 * (exp (s.logV-s.logH) * s.theta^2), fun u hu => ?_⟩
  have e : exp ((s.logV-s.logH+s.logV-(s.logH+u))/2) ≤ exp (s.logV-s.logH) :=
    exp_le_exp.mpr (by cash)
  have h := SPD.dsq_hv_le s.logH s.logV (s.logH+u) s.logV s.theta 0
  rw [s.hv_coords] at h
  rw [← dsq_shear _ _ _ (-a), dsq, ← SPD.dsq_pull _ _ SPD.swapXY]
  have k : ((step r (align q a) u).shear (-a)).row.pull SPD.swapXY =
      SPD.hv (s.logH+u) s.logV 0 := by simp [step,align,shear,row,s,SPD.swap_hv_zero]
  rw [k]
  change s.dsq _ + r/2 * (q.c+2*u/r-q.c)^2 ≤ _
  cash unfold [b]

/-- If a cost would break the horizontal cone centered on `q` (paying distance
through `D`), can detect by a single vertical test (`p,t`). Strict slack. -/
theorem shoot (hr : 0 < r) (q : Param) {H D : ℝ} (hD : 0 ≤ D)
    (hh : H < J r q * exp (-√(b r) * D)) :
    ∃ p : Param, p.θ ≠ 0 ∧ H < L r p ∧
      ∃ t > (0:ℝ), D + ρ r q (step r p t) < √(b r) * t := by
  have hb := b_pos hr
  have he : ∀ᶠ s in 𝓝[>] (D/√(b r)), H < J r q * exp (b r * -s) := by
    have c : Continuous fun s => J r q * exp (b r * -s) := by fun_prop
    apply (c.continuousWithinAt).eventually
    refine lt_mem_nhds ?_
    dsimp
    rwa [show b r * -(D / √(b r)) = -√(b r) * D by cash]
  obtain ⟨s,hs,hh⟩ := (eventually_mem_nhdsWithin.and he).exists
  change D / √(b r) < s at hs
  obtain ⟨a,ha,hp⟩ := exists_align q hh
  refine ⟨step r (align q a) (-s), ha, by rwa [L_step], ?_⟩
  obtain ⟨C,hC⟩ := dsq_align hr q a
  -- After squaring, the linear term in u only needs to exceed C.
  have hlin : 0 < 2 * √(b r) * (√(b r) * s - D) := by cash
  obtain ⟨u, hu, hlarge⟩ := exists_pos_lt_mul hlin C
  refine ⟨s+u,by cash,?_⟩
  rw [step_add,show -s + (s+u) = u by cash]
  suffices ρ r q (step r (align q a) u) < √(b r)*u + (√(b r)*s-D) by cash
  apply lt_of_pow_lt_pow_left₀ 2 (by cash)
  rw [sq_ρ hr]
  apply lt_of_le_of_lt (hC u hu.le)
  cash

/-- The cone gives the desired horizontal minimum. -/
theorem horizontal (hr : 0 < r) {m : ℝ} (hm : 0 < m) (v D : ℝ) :
    r + m/2 * dsq r (x r m v) (y v) ≤
    J r (x r m v) * exp (-√(b r) * D) + m/2 * D^2 := by
  rw [dsq_xy hr,J_zero _ _ rfl]
  dsimp [x]
  rw [mul_assoc r, ←exp_add]
  calc
    _ ≤ r * ((r/m+2/m+-√(b r) * D)+1) + m/2 * D^2 := by
      have e : r/m+2/m = b r * (r/m) := by cash unfold [b]
      cash [(√(b r)*(r/m)-D)^2, b_pos hr, b r * (r/m)^2]
    _ ≤ _ := by gcongr; apply add_one_le_exp
