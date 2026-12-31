/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.Lip
public import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Lipschitz bounds from a decreasing potential

Projection onto a complete convex cone splits a displacement into orthogonal
parts in the cone and its dual. When the cone contains its dual, these parts
give common lower and upper bounds. The two paths between the original points
cancel the intermediate potential values and preserve the Lipschitz constant.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10.ConeDrop

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : Set E}

/-- The negative of the projection residual lies in the dual cone. -/
private theorem decompose (hc : IsComplete C) (hv : Convex ℝ C) (hz : (0 : E) ∈ C)
    (ha : ∀ p ∈ C, ∀ q ∈ C, p + q ∈ C) (v : E) :
    ∃ p ∈ C, ∃ q : E, v = p - q ∧ ⟪p, q⟫ = 0 ∧ ∀ w ∈ C, 0 ≤ ⟪q, w⟫ := by
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, hz⟩ hc hv v
  have hproj := (norm_eq_iInf_iff_real_inner_le_zero hv hp).mp hmin
  have hdual : ∀ w ∈ C, 0 ≤ ⟪p - v, w⟫ := by
    intro w hw
    rw [← neg_sub, inner_neg_left, neg_nonneg]
    simpa only [add_sub_cancel_right] using hproj (w + p) (ha w hw p hp)
  refine ⟨p, hp, p - v, (sub_sub_cancel p v).symm, ?_, hdual⟩
  rw [real_inner_comm]
  apply le_antisymm _ (hdual p hp)
  rw [← neg_sub, inner_neg_left]
  simpa only [zero_sub, inner_neg_right] using hproj 0 hz

/-- The two common bounds are as far apart as the original pair. -/
private theorem common_bounds {x y o p q : E} {r : ℝ}
    (hx : x ∈ ball o (r / 3)) (hy : y ∈ ball o (r / 3))
    (hp : p ∈ C) (hq : q ∈ C) (hd : y - x = p - q) (ho : ⟪p, q⟫ = 0) :
    ∃ a ∈ ball o r, ∃ b ∈ ball o r,
      x - a ∈ C ∧ y - a ∈ C ∧ b - x ∈ C ∧ b - y ∈ C ∧ dist a b = dist x y := by
  have hsq := norm_sub_sq_eq_norm_sq_add_norm_sq_real ho
  rw [← hd, ← dist_eq_norm] at hsq
  have hp_le : ‖p‖ ≤ dist y x := by
    apply nonneg_le_nonneg_of_sq_le_sq dist_nonneg
    rw [hsq]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  have hq_le : ‖q‖ ≤ dist y x := by
    apply nonneg_le_nonneg_of_sq_le_sq dist_nonneg
    rw [hsq]
    exact le_add_of_nonneg_left (mul_self_nonneg _)
  have near (z : E) (hz : dist z x ≤ dist y x) : z ∈ ball o r := by
    rw [mem_ball]
    linarith only [dist_triangle z x o, hz, dist_triangle_right y x o,
      mem_ball.mp hx, mem_ball.mp hy]
  have lower : x - q ∈ ball o r := by
    apply near
    rw [dist_comm, dist_eq_norm, sub_sub_cancel]
    exact hq_le
  have upper : x + p ∈ ball o r := by
    apply near
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hp_le
  refine ⟨x - q, lower, x + p, upper, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [sub_sub_cancel]
  · rw [show y - (x - q) = (y - x) + q by abel, hd, sub_add_cancel]
    exact hp
  · rwa [add_sub_cancel_left]
  · rw [show x + p - y = p - (y - x) by abel, hd, sub_sub_cancel]
    exact hq
  · rw [dist_comm, dist_comm x y, dist_eq_norm, dist_eq_norm, hd,
      show x + p - (x - q) = p + q by abel]
    exact (norm_add_eq_sqrt_iff_real_inner_eq_zero.mpr ho).trans
      (norm_sub_eq_sqrt_iff_real_inner_eq_zero.mpr ho).symm

/-- A complete convex cone preserves every potential's Lipschitz constant on
the concentric ball of one third the radius exactly when it contains its dual. -/
public theorem drop_iff (hc : IsComplete C) (hv : Convex ℝ C) (hz : (0 : E) ∈ C)
    (ha : ∀ p ∈ C, ∀ q ∈ C, p + q ∈ C) :
    (∀ v : E, (∀ w ∈ C, 0 ≤ ⟪v, w⟫) → v ∈ C) ↔
      ∀ (F : Type) [PseudoMetricSpace F] (f : E → F) (g : E → ℝ) (L : ℝ≥0) (o : E) (r : ℝ),
        LipschitzOnWith L g (ball o r) →
        (∀ a ∈ ball o r, ∀ b ∈ ball o r, b - a ∈ C → dist (f a) (f b) ≤ g a - g b) →
        LipschitzOnWith L f (ball o (r / 3)) := by
  constructor
  · intro hdual F _ f g L o r hg h
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    obtain ⟨p, hp, q, hd, ho, hq⟩ := decompose hc hv hz ha (y - x)
    obtain ⟨a, ha', b, hb, hax, hay, hxb, hyb, hab⟩ :=
      common_bounds hx hy hp (hdual q hq) hd ho
    have hr : r / 3 ≤ r := by
      linarith only [mem_ball.mp hx, dist_nonneg (x := x) (y := o)]
    have hx' := ball_subset_ball hr hx
    have hy' := ball_subset_ball hr hy
    have via_lower := (dist_triangle_left (f x) (f y) (f a)).trans
      (add_le_add (h a ha' x hx' hax) (h a ha' y hy' hay))
    have via_upper := (dist_triangle_right (f x) (f y) (f b)).trans
      (add_le_add (h x hx' b hb hxb) (h y hy' b hb hyb))
    have bound := hg.dist_le_mul a ha' b hb
    rw [Real.dist_eq, hab] at bound
    linarith only [via_lower, via_upper, (le_abs_self _).trans bound]
  · intro transfer v hv'
    obtain ⟨p, hp, q, hd, ho, hq⟩ := decompose hc hv hz ha v
    -- Testing the functional of v against the potential of p forces equal norms.
    let r := 3 * (‖v‖ + 1)
    have hg : LipschitzOnWith ‖p‖₊ (fun z => -⟪p, z⟫) (ball (0 : E) r) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro a _ b _
      rw [Real.dist_eq, neg_sub_neg, ← inner_sub_right, dist_comm, dist_eq_norm]
      exact abs_real_inner_le_norm p (b - a)
    have hf : LipschitzOnWith ‖p‖₊ (fun z => ⟪v, z⟫) (ball (0 : E) (r / 3)) := by
      apply transfer ℝ _ _ _ _ _ hg
      intro a _ b _ hab
      rw [dist_comm, Real.dist_eq, ← inner_sub_right, abs_of_nonneg (hv' _ hab),
        neg_sub_neg, ← inner_sub_right, hd, inner_sub_left]
      exact sub_le_self _ (hq _ hab)
    have hv_ball : v ∈ ball (0 : E) (r / 3) := by
      rw [mem_ball, dist_zero_right]
      unfold r
      linarith
    have hzero : (0 : E) ∈ ball (0 : E) (r / 3) := by
      apply mem_ball_self
      unfold r
      positivity
    have bound := hf.dist_le_mul v hv_ball 0 hzero
    rw [inner_zero_right, Real.dist_eq, sub_zero, real_inner_self_eq_norm_mul_norm,
      abs_of_nonneg (mul_self_nonneg _), dist_zero_right, coe_nnnorm] at bound
    have hsq := norm_sub_sq_eq_norm_sq_add_norm_sq_real ho
    rw [← hd] at hsq
    have hnorm : ‖v‖ ≤ ‖p‖ := by
      by_contra! hlt
      exact bound.not_gt (mul_lt_mul_of_pos_right hlt ((norm_nonneg p).trans_lt hlt))
    have hzero_q : ‖q‖ ≤ 0 := by
      apply nonneg_le_nonneg_of_sq_le_sq le_rfl
      rw [zero_mul]
      linarith only [hsq, mul_self_le_mul_self (norm_nonneg v) hnorm]
    rwa [hd, norm_le_zero_iff.mp hzero_q, sub_zero]

/-- Restrict both local hypotheses to a common ball before applying the transfer. -/
public theorem lipAt_of_drop (hc : IsComplete C) (hv : Convex ℝ C) (hz : (0 : E) ∈ C)
    (ha : ∀ p ∈ C, ∀ q ∈ C, p + q ∈ C)
    (hdual : ∀ v : E, (∀ w ∈ C, 0 ≤ ⟪v, w⟫) → v ∈ C)
    {F : Type} [PseudoMetricSpace F] {f : E → F} {g : E → ℝ} {s : Set E} {x : E}
    (hs : s ∈ 𝓝 x) (hg : LipAt g x)
    (h : ∀ a ∈ s, ∀ b ∈ s, b - a ∈ C → dist (f a) (f b) ≤ g a - g b) :
    LipAt f x := by
  obtain ⟨t, ht, L, hl⟩ := hg
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hs ht)
  refine ⟨ball x (r / 3), ball_mem_nhds x (by positivity), L, ?_⟩
  apply (drop_iff hc hv hz ha).mp hdual F f g L x r (hl.mono (hsub.trans inter_subset_right))
  exact fun a ha' b hb => h a (hsub ha').1 b (hsub hb).1

/-- Rank-one covariances test membership in the positive semidefinite cone. -/
public theorem lipAt_of_psd_drop {I : Type} [Finite I] {F : Type} [PseudoMetricSpace F]
    {f : HMat I → F} {g : HMat I → ℝ} {s : Set (HMat I)} {x : HMat I}
    (hs : s ∈ 𝓝 x) (hg : LipAt g x)
    (h : ∀ a ∈ s, ∀ b ∈ s, 0 ≤ b - a → dist (f a) (f b) ≤ g a - g b) :
    LipAt f x := by
  refine lipAt_of_drop (C := Set.Ici (0 : HMat I)) isClosed_Ici.isComplete (convex_Ici 0)
    self_mem_Ici ?_ ?_ hs hg h
  · intro A hA B hB
    exact mem_Ici.mpr (add_nonneg (mem_Ici.mp hA) (mem_Ici.mp hB))
  · intro A hA
    apply mem_Ici.mpr
    apply HMat.nonneg_iff.mpr
    intro u
    rw [← HMat.inner_cov]
    exact hA u.cov (mem_Ici.mpr (QMat.cov_nonneg u))

end OAI.NumberTheory.BSD.RADCOM.C10.ConeDrop
