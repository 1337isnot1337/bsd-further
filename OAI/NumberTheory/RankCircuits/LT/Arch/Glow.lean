/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Probe

/-!
# Characterizing the matrix coefficient

The matrix coefficient has to be a multiple of `glow`. The candidate is
checked explicitly by an Abel calculation. All the uniqueness takes is
bi-equivariance and access to the rich test family.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open XL.Auto GL2

namespace Arch

lemma night_on {g : GL2 ℝ} (hg : g ∈ pos ℝ) : night.α g = spin g :=
  onPos_eq hg _

def glow (g : GL2 ℝ) : ℂ := 2 / night.α g

lemma glow_cont : Continuous glow := by
  rw [continuous_iff_continuousAt]
  intro g
  by_cases hg : g ∈ pos ℝ
  · exact continuousAt_const.div night.glossy.continuous.continuousAt (night.ne hg)
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Components.clopen_pos.1.isOpen_compl.mem_nhds hg] with x hx
    simp [glow, night.zero hx]

private def half (h : Knob) (t : ℝ) : ℂ := braid h t / (Real.cosh (t / 2) : ℂ)

private lemma glow_tri (h : Knob) (k : rots ℝ) (z t : ℝ) :
    (∫ u, night.kernel h (tri z t u * (k:GL2 ℝ)) * glow (tri z t u * (k:GL2 ℝ))) =
      (h.curve z : ℂ) * half h t := by
  -- The phase cancels pointwise, leaving twice the radial profile.
  have weight : (night.val t : ℂ) = 2 * (Real.cosh (t / 2) : ℂ) := by
    simp [night]
  rw [half, ← night.profile_integral h z t, weight, ← integral_const_mul, ← integral_div,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have ne := night.ne (mul_mem (tri_pos z t u) k.2.2)
  have : (Real.cosh (t / 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  simp only [Shade.kernel, recipe, depth_mul, depth_orth k.2.1, depth_tri, add_zero,
    radial_mul_orth _ k.2.1, glow]
  field_simp

private lemma integral_half (h : Knob) : (∫ t, half h t) = 1 := by
  have ne (t : ℝ) : (Real.cosh (t/2) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have i : Integrable (half h) := by
    unfold half braid
    simp only [mul_div_assoc]
    have := h.curve_smooth.continuous
    exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      ((h.curve_compact.comp_left Complex.ofReal_zero).mul_right)
  rw [pair_neg i, ← Complex.ofReal_one, ← h.curve_one, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [half, braid, neg_div, neg_neg, Real.cosh_neg, h.curve_even t, smul_eq_mul]
  have := ne t
  field_simp
  rw [Real.cosh_eq]
  push_cast; ring

lemma glow_eval (h : Knob) : night.out h glow = 1 := by
  have step (k : rots ℝ) (z t) :
      (∫ u, night.kernel h (tri z t u * (k:GL2 ℝ)⁻¹) * glow (tri z t u * (k:GL2 ℝ)⁻¹)) =
        (h.curve z : ℂ) * half h t := glow_tri h k⁻¹ z t
  rw [night.eval h glow_cont]
  simp [Shade.showAt, step, integral_const_mul, integral_half,
    integral_complex_ofReal, h.curve_one]

lemma trim {g : GL2 ℝ} (hg : g ∈ pos ℝ) (D : ℝ) :
    ∃ m ∈ pos ℝ, depth m = D ∧ radial m = radial g ∧
      night.α m = night.α g ∧ ∃ s, m = scalar (ray ℝ s) * g := by
  obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots hg
  let l : rots ℝ := ⟨k,hk⟩
  refine ⟨tri D t u * l, mul_mem (tri_pos ..) hk.2, ?_, ?_, ?_, D-z, ?_⟩
  · rw [depth_mul, depth_tri, depth_orth l.2.1, add_zero]
  · rw [radial_mul_orth _ l.2.1, radial_mul_orth _ hk.1, radial_tri, radial_tri]
  · rw [night.right, night.right _ l, night_on (tri_pos ..), night_on (tri_pos ..)]
    rw [spin_tri, spin_tri]
  · rw [← mul_assoc, scalar_mul_tri, sub_add_cancel]

lemma radial_zero {f : GL2 ℝ → ℂ} (cf : Continuous f)
    (hf : ∀ h, night.out h f = 0)
    (rad : ∀ x ∈ pos ℝ, ∀ y ∈ pos ℝ, radial x = radial y →
      night.α x * f x = night.α y * f y)
    {g : GL2 ℝ} (hg : g ∈ pos ℝ) : f g = 0 := by
  by_contra h
  let c := (night.α g * f g)⁻¹
  let v x := c * f x
  -- At depth zero the upper unipotent with entry √(r - 2) has radial value r for r ≥ 2.
  let rep (r : ℝ) := tri 0 0 (Real.sqrt (r - 2))
  have section_eq {r : ℝ} (hr : 2 ≤ r) : radial (rep r) = r := by
    unfold rep
    rw [radial_tri, zero_div,
      Real.cosh_zero, Real.exp_zero, mul_one, one_mul, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr hr), add_sub_cancel]
  let F r := (night.α (rep r) * v (rep r)).re
  have cv : Continuous v := continuous_const.mul cf
  have cs : Continuous rep := by
    unfold rep
    fun_prop
  have cF : Continuous F :=
    Complex.continuous_re.comp ((night.glossy.continuous.mul cv).comp cs)
  have value (x) (hx : x ∈ pos ℝ) : (night.α x * v x).re = F (radial x) := by
    have eq := rad x hx (rep (radial x)) (tri_pos ..) (section_eq (radial_floor hx)).symm
    unfold F v
    rw [mul_left_comm, eq, mul_left_comm]
  have pos : 0 < F (radial g) := by
    rw [← value g hg]
    unfold v c
    rw [mul_left_comm, inv_mul_cancel₀ (mul_ne_zero (night.ne hg) h)]
    exact zero_lt_one
  have zero (h : Knob) : (night.out h v).re = 0 := by
    rw [show night.out h v = c * night.out h f from Amp.eval_left _ c cf, hf, mul_zero]
    rfl
  have z := night_rich.probe v cv zero (radial g) (radial_floor hg) (by
    filter_upwards [(cF.tendsto _).eventually (eventually_gt_nhds pos)] with r hr x hx e
    rw [value x hx, e]
    exact hr.le)
  exact pos.ne' (z.self_of_nhds (rep (radial g)) (depth_tri ..) (section_eq (radial_floor hg)))

lemma characterize {W : GL2 ℝ → ℂ} (cw : Continuous W) (N : ℂ)
    (center : ∀ z x, W (scalar (ray ℝ z) * x) = W x)
    (left : ∀ (k : rots ℝ) x, W ((k:GL2 ℝ) * x) = night.χ k * W x)
    (right : ∀ (k : rots ℝ) x, W (x * (k:GL2 ℝ)) = night.χ k * W x)
    (eval : ∀ h, night.out h W = N)
    {g : GL2 ℝ} (hg : g ∈ pos ℝ) :
    W g = N * glow g := by
  apply sub_eq_zero.mp
  have c : Continuous (fun g => N * glow g) := continuous_const.mul glow_cont
  have b : Continuous (fun g => W g - N * glow g) := cw.sub c
  refine radial_zero b (fun h => by
    rw [Amp.eval_sub _ cw c, eval,
      Amp.eval_left _ _ glow_cont, glow_eval, mul_one, sub_self]) ?_ hg
  intro x hx y hy e
  simp only [mul_sub, glow]
  congr 1
  · obtain ⟨m,hm,d,r,n,z,q⟩ := trim hx (depth y)
    rw [← n, ← show W m = W x from by rw [q,center]]
    obtain ⟨k,hk,l,hl,mly⟩ := kak hm hy (r.trans e) d
    rw [mly, night.right _ ⟨l,hl⟩, night.left' ⟨k,hk⟩, right ⟨l,hl⟩, left ⟨k,hk⟩]
    have := night.χ_ne ⟨k,hk⟩
    have := night.χ_ne ⟨l,hl⟩
    field_simp
  · have := night.ne hx
    have := night.ne hy
    field_simp

end Arch
end OAI.NumberTheory.RankCircuits.LT
