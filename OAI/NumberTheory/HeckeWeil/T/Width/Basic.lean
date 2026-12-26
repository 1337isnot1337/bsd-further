/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import OAI.NumberTheory.HeckeWeil.T.Compare
public import OAI.NumberTheory.Transcendence.TensorRate.FlatDiagonal

/-!
# Gaussian widths

Reuse `OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate` for basic facts. Also a bound in terms
of radius and dimension via an orthonormal frame.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open MeasureTheory
open scoped Classical

open OAI.NumberTheory.Transcendence.TensorRate ProbabilityTheory
open scoped Pointwise RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

export OAI.NumberTheory.Transcendence.TensorRate
  (width_empty width_nonneg width_mono width_singleton width_pair width_triangle width_add
    width_isometry width_smul)

namespace Width

lemma insert_le [DecidableEq E] {s : Finset E} {a : E} (ha : a ∈ s) (x : E) :
    width (insert x s) ≤ dist x a + width s := by
  calc
    _ ≤ width ({x - a, 0} + s) := by
      apply width_mono
      intro y hy
      rw [Finset.mem_add]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨y - a, by simp, a, ha, sub_add_cancel _ _⟩
      · exact ⟨0, by simp, y, hy, zero_add _⟩
    _ = _ := by
      rw [width_add (Finset.insert_nonempty ..) ⟨_, ha⟩, width_pair, dist_zero_right, dist_eq_norm]

lemma le_sum (s : Finset E) : width s ≤ ∑ x ∈ s, ‖x‖ := by
  apply (width_mono (Finset.subset_insert (0 : E) s)).trans
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.insert_comm, Finset.sum_insert hx]
    refine (insert_le (Finset.mem_insert_self 0 s) _).trans ?_
    rw [dist_zero_right]; gcongr

lemma ball {s : Finset E} {R : ℝ} (hr : 0 ≤ R) (h : ∀ x ∈ s, ‖x‖ ≤ R) :
    width s ≤ 2 * Module.finrank ℝ E * R := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [width_empty]; positivity
  borelize E
  let b := stdOrthonormalBasis ℝ E
  have nb (i) := b.orthonormal.norm_eq_one i
  have integ i : Integrable (fun g => |⟪g, b i⟫|) (stdGaussian E) := by
    have hj := DiagonalPrice.integrable_support _ (Finset.singleton_nonempty (b i))
    unfold DiagonalPrice.support at hj
    exact (by simpa using hj.abs)
  rw [width_eq hs]
  calc
    _ ≤ Real.sqrt (2 * Real.pi) *
        ∫ g, (∑ i, |⟪g, b i⟫|) * R ∂(stdGaussian E) := by
      gcongr 1
      apply integral_mono (DiagonalPrice.integrable_support s hs)
        ((integrable_finsetSum _ fun i _ => integ i).mul_const R)
      intro g
      apply Finset.sup'_le
      intro x hx
      refine ((le_abs_self ⟪g, x⟫).trans (norm_inner_le_norm (𝕜 := ℝ) g x)).trans
        (mul_le_mul ?_ (h _ hx) (norm_nonneg _) (by positivity))
      calc
        ‖g‖ = ‖∑ i, ⟪b i, g⟫ • b i‖ := by rw [b.sum_repr']
        _ ≤ _ := (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => by
          rw [norm_smul, Real.norm_eq_abs, nb, mul_one, real_inner_comm])
    _ = _ := by
      rw [integral_mul_const, integral_finsetSum _ (fun i _ => integ i),
        ← mul_assoc, Finset.mul_sum]
      simp_rw [DiagonalPrice.normalized_integral_abs_inner, nb]
      simp [mul_comm]

lemma finrank_site : Module.finrank ℝ Site = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × Plane)).finrank_eq]
  simp [Plane]

lemma ball_site {s : Finset Site} {R : ℝ} (hr : 0 ≤ R) (h : ∀ x ∈ s, ‖x‖ ≤ R) :
    width s ≤ 10 * R := by
  refine (ball hr h).trans ?_
  rw [finrank_site]
  gcongr; norm_num

end Width

end OAI.NumberTheory.HeckeWeil.T
