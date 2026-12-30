/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.SPD.Arrow
public import OAI.NumberTheory.RankCircuits.SPD.Order

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SPD
open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]
open Real (exp)

private theorem le_of_affine_bound {a b : ℝ} (K : ℝ)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, a ≤ (1 - t) * b + t * K) : a ≤ b := by
  have cont : Continuous fun t : ℝ => (1 - t) * b + t * K := by fun_prop
  suffices a ≤ (1 - 0) * b + 0 * K by simpa
  apply ge_of_tendsto (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0))
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht using h t ht

/-- A convex function doesn't increase along a ray where it's bounded above. -/
theorem ray_le
    {f : ℝ → ℝ} (hc : ∀ s, 0 ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1, f (t * s) ≤ (1 - t) * f 0 + t * f s)
    (K : ℝ) (hb : ∀ s, 0 ≤ s → f s ≤ K)
    {r : ℝ} (hr : 0 ≤ r)
    : f r ≤ f 0 := by
  -- Write r as the point at fraction t of the way from 0 to r / t.
  apply le_of_affine_bound K
  rintro t ⟨ht, ht₁⟩
  have hs := div_nonneg hr ht.le
  have bound := hc _ hs t ⟨ht.le, ht₁⟩
  rw [mul_div_cancel₀ _ ht.ne'] at bound
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb _ hs) ht.le))

omit [DecidableEq n] in
theorem exists_expand {p q : SPD n} {x : n → ℝ} (hx : x ≠ 0) (h : q.eval x < p.eval x)
    : ∃ s ≥ 0, q ≤ (p.arrow x (-s)).scale s := by
  classical
  let a := (p.eval x - q.eval x) / q.eval x
  have ha : 0 < a := div_pos (sub_pos.mpr h) (q.eval_pos hx)
  have ax : (1 + a) * q.eval x = p.eval x := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ (q.eval_pos hx).ne']; ring
  let s := dist p q + a⁻¹
  refine ⟨s, by unfold s; positivity, ?_⟩
  intro y
  let b := (y ⬝ᵥ p.mat *ᵥ x) / p.eval x
  let z := y - b • x
  have hz : z ⬝ᵥ p.mat *ᵥ x = 0 := by
    unfold z b
    rw [sub_dotProduct, smul_dotProduct, ← eval, smul_eq_mul, div_mul_cancel₀ _ (p.eval_pos hx).ne',
      sub_self]
  let r := (p.arrow x (-s)).scale s
  have rz : z ⬝ᵥ r.mat *ᵥ x = 0 := by
    simp [r, mat_scale, smul_mulVec, mulVec_arrow_self, dotProduct_smul, hz]
  have ey : y = b • x + z := by unfold z; abel
  rw [ey]
  refine (q.eval_add_le _ _ ha).trans ?_
  change _ ≤ r.eval _
  rw [eval_add, smul_dotProduct, r.dot_swap, rz, smul_zero, mul_zero, add_zero]
  apply add_le_add
  · apply le_of_eq
    rw [eval_smul, eval_smul, mul_left_comm, ax]
    unfold r
    rw [eval_scale, eval_arrow_self, ← mul_assoc (exp s), ← Real.exp_add]
    simp
  · unfold r
    rw [eval_scale, eval_arrow, hz]
    simp
    apply (mul_le_mul_of_nonneg_left (p.eval_le q z) (by positivity : 0 ≤ 1 + a⁻¹)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (p.eval_nonneg _)
    rw [mul_comm, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp a⁻¹]) (Real.exp_pos _).le

/-- Comparison on horoballs, in particular equality on horospheres. -/
theorem horo_le
    {f : SPD n → ℝ} {x : n → ℝ}
    (hc : ∀ p q : SPD n, ∀ t ∈ Set.Icc (0 : ℝ) 1, f (p.chord q t) ≤ (1 - t) * f p + t * f q)
    (hb : ∀ R, ∃ K, ∀ p : SPD n, p.eval x ≤ R → f p ≤ K)
    {q p : SPD n} (h : q.eval x ≤ p.eval x)
    : f q ≤ f p := by
  have ray {q p : SPD n} (hz : ∀ s, 0 ≤ s → (p.chord q s).eval x ≤ p.eval x) : f q ≤ f p := by
    obtain ⟨K, hK⟩ := hb (p.eval x)
    simpa only [chord_one, chord_zero] using
      ray_le
        (f := fun s => f (p.chord q s))
        (fun s _ t ht => by
          simpa only [chord_chord, mul_zero, zero_add] using hc (p.chord q 0) (p.chord q s) t ht)
        K
        (fun s hs => hK _ (hz s hs))
        zero_le_one
  by_cases hx : x = 0
  · exact ray (by simp [hx])
  have mono : Monotone f := by
    intro q p le
    apply ray
    intro s hs
    rw [chord_comm]
    have m := chord_mono le (show 1 - s ≤ 1 by linarith)
    rw [chord_one] at m
    exact m x
  -- Scaling p by any positive t gives the strict inequality needed for expansion.
  apply le_of_affine_bound (f (p.scale 1))
  intro t ht
  have bound := hc (p.scale 0) (p.scale 1) t ⟨ht.1.le, ht.2⟩
  rw [chord_scale, chord_self, mul_zero, mul_one, zero_add, scale_zero] at bound
  refine le_trans ?_ bound
  have lt : q.eval x < (p.scale t).eval x := by
    rw [eval_scale]
    exact lt_of_le_of_lt h (lt_mul_of_one_lt_left (p.eval_pos hx) (Real.one_lt_exp_iff.mpr ht.1))
  obtain ⟨s, _, le⟩ := exists_expand hx lt
  refine (mono le).trans (ray ?_)
  generalize p.scale t = r
  intro u _
  conv_lhs => arg 1; arg 1; rw [← r.scale_zero]
  rw [chord_scale, chord_arrow_right, eval_scale, eval_arrow_self, ← mul_assoc, ← Real.exp_add]
  simp

end OAI.NumberTheory.RankCircuits.SPD
