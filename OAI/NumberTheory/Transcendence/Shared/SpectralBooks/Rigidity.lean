/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Inner product rigidity

Two crossed placements bound pairs of derivatives of the norm. Testing those
derivatives on the diagonals of a parallelogram gives the parallelogram law.
See `ShiftedCrossingCost.innerProductSpace`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Shorten

/-! # Moving the two crossing centers at smooth unit vectors

The shifted crossing supplies a lower bound on the larger of the two placement costs.
Testing it on small displacements gives the manuscript's squared dual norm inequality.
-/

noncomputable section
open Filter Topology
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement. -/
@[expose] public def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E), ‖x‖ = 1 → ‖y‖ = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2 → ∀ p m : E,
    t + u ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
      (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

private theorem exists_positive_direction (L : E →L[ℝ] ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : r < ‖L‖) : ∃ z : E, r * ‖z‖ < L z := by
  obtain ⟨z, hz⟩ := L.exists_mul_lt_of_lt_opNorm hr h
  rw [Real.norm_eq_abs, lt_abs] at hz
  rcases hz with h | h
  · exact ⟨z, h⟩
  · exact ⟨-z, by simpa using h⟩

private theorem eventually_cost_lt {x y z : E} {f g : E →L[ℝ] ℝ} {t u r : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    (hz : r * ‖z‖ < t * f z + u * g z) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ‖ε • z‖ * r < t + u := by
  let cost (ε : ℝ) := t * ‖x - ε • z‖ + u * ‖y - ε • z‖ + ε * (‖z‖ * r)
  have dx : HasDerivAt (fun ε : ℝ => ‖x - ε • z‖) (-f z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hf.hasLineDerivAt (-z)
  have dy : HasDerivAt (fun ε : ℝ => ‖y - ε • z‖) (-g z) 0 := by
    simpa [HasLineDerivAt, sub_eq_add_neg] using hg.hasLineDerivAt (-z)
  have hd : HasDerivAt cost (t * -f z + u * -g z + ‖z‖ * r) 0 := by
    simpa [cost, Pi.add_def] using ((dx.const_mul t).add (dy.const_mul u)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖z‖ * r))
  have hs := hd.hasDerivWithinAt (s := Set.Ioi (0 : ℝ)) |>.limsup_slope_le'
    (Set.notMem_Ioi.mpr le_rfl) (show t * -f z + u * -g z + ‖z‖ * r < 0 by linarith)
  filter_upwards [hs, self_mem_nhdsWithin] with ε hε hpos
  have hp : 0 < ε := hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hp, zero_mul, sub_lt_zero] at hε
  simpa [cost, norm_smul, Real.norm_eq_abs, abs_of_pos hp, mul_assoc, hx, hy] using hε

/-- Equation (crossing-dual) at the smooth unit vectors. A failed inequality provides
a single shift and directions along which both placement costs strictly decrease. -/
theorem ShiftedCrossingCost.smooth_dual {x y : E} {f g : E →L[ℝ] ℝ}
    (cost : ShiftedCrossingCost E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : HasFDerivAt (‖·‖) f x) (hg : HasFDerivAt (‖·‖) g y)
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    ‖t • f + u • g‖ ^ 2 + ‖t • f - u • g‖ ^ 2 ≤ 2 * (t ^ 2 + u ^ 2) := by
  let A := ‖t • f + u • g‖
  let B := ‖t • f - u • g‖
  let S := t ^ 2 + u ^ 2
  have htf : ‖t • f‖ ≤ t := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using
      mul_le_mul_of_nonneg_left (hf.le_of_lipschitz lipschitzWith_one_norm) ht.le
  have hug : ‖u • g‖ ≤ u := by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hu] using
      mul_le_mul_of_nonneg_left (hg.le_of_lipschitz lipschitzWith_one_norm) hu.le
  have hA : A ≤ t + u := (norm_add_le _ _).trans (add_le_add htf hug)
  have hB : B ≤ t + u := (norm_sub_le _ _).trans (add_le_add htf hug)
  have hA₀ : 0 ≤ A := norm_nonneg _
  have hB₀ : 0 ≤ B := norm_nonneg _
  have hA₂ : A ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ A) hA, sq_nonneg (t-u)]
  have hB₂ : B ^ 2 ≤ 2 * S := by
    dsimp [S]; nlinarith [sq_le_sq' (by linarith : -(t + u) ≤ B) hB, sq_nonneg (t-u)]
  change A ^ 2 + B ^ 2 ≤ 2 * S
  by_contra! hfail
  let δ := (A ^ 2 - B ^ 2) / 2
  have hmin : -S < δ := by dsimp [δ]; linarith
  have hmax : δ < S := by dsimp [δ]; linarith
  have hplus : Real.sqrt (S + δ) < A := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S + δ by linarith), show S + δ < A ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S + δ)]
  have hminus : Real.sqrt (S - δ) < B := by
    nlinarith [Real.sq_sqrt (show 0 ≤ S - δ by linarith), show S - δ < B ^ 2 by dsimp [δ]; linarith,
      Real.sqrt_nonneg (S - δ)]
  obtain ⟨p, hp⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hplus
  obtain ⟨m, hm⟩ := exists_positive_direction _ (Real.sqrt_nonneg _) hminus
  have hg' : HasFDerivAt (‖·‖) (-g) (-y) := by
    simpa using hg.hasFDerivAt_norm_smul_neg (show (-1 : ℝ) < 0 by norm_num)
  have ep := eventually_cost_lt hx hy hf hg (t := t) (u := u) (z := p) (by simpa using hp)
  have em := eventually_cost_lt hx (norm_neg y ▸ hy) hf hg' (t := t) (u := u) (z := m)
    (by simpa [sub_eq_add_neg] using hm)
  obtain ⟨ε, h₁, h₂⟩ := (ep.and em).exists
  exact (not_lt_of_ge (cost x y hx hy t u δ ht hu hmin hmax (ε • p) (ε • m)))
    (max_lt h₁ h₂)

end

end

end

section -- DualNorming

/-! # Norming by derivatives of the norm

The derivative of a norm at any nonzero differentiability point also occurs
at the normalization of that point. In finite dimension these derivatives
approximate the norm of every vector from below.
-/

open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of the norm at its differentiable unit vectors. -/
def smoothNormDerivatives (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] ℝ) :=
  {f | ∃ x : E, ‖x‖ = 1 ∧ HasFDerivAt (fun z : E => ‖z‖) f x}

theorem smoothNormDerivatives_norm_le_one {f : E →L[ℝ] ℝ}
    (hf : f ∈ smoothNormDerivatives E) : ‖f‖ ≤ 1 := by
  obtain ⟨x, _, hx⟩ := hf
  rw [← hx.fderiv]
  exact NNReal.coe_one ▸ norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_one_norm (E := E))

theorem exists_smoothNormDerivative_gt [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E) {r : ℝ} (hr : r < ‖v‖) :
    ∃ f ∈ smoothNormDerivatives E, r < f v := by
  obtain ⟨x, hxv, hx⟩ := Metric.dense_iff.mp (dense_differentiableAt_norm (E := E))
    v ((‖v‖ - r) / 2) (by linarith)
  change DifferentiableAt ℝ (fun z : E => ‖z‖) x at hx
  have hx0 : x ≠ 0 := fun h => not_differentiableAt_norm_zero E (h ▸ hx)
  let f := fderiv ℝ (fun z : E => ‖z‖) x
  have hmem : f ∈ smoothNormDerivatives E :=
    ⟨‖x‖⁻¹ • x, norm_smul_inv_norm (𝕜 := ℝ) hx0,
      hx.hasFDerivAt.hasFDerivAt_norm_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  refine ⟨f, hmem, ?_⟩
  have hdiff : f (x - v) ≤ ‖x - v‖ := calc
    f (x - v) ≤ ‖f (x - v)‖ := le_norm_self _
    _ ≤ ‖f‖ * ‖x - v‖ := f.le_opNorm _
    _ ≤ 1 * ‖x - v‖ := by gcongr; exact smoothNormDerivatives_norm_le_one hmem
    _ = ‖x - v‖ := one_mul _
  rw [map_sub, show f x = ‖x‖ from hx.fderiv_norm_self] at hdiff
  rw [Metric.mem_ball, dist_eq_norm] at hxv
  have htri := norm_sub_norm_le v x
  rw [norm_sub_rev] at htri
  linarith

end

section -- Norm

/-! # Testing the dual bound on the diagonals -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Applying the upper parallelogram bound to the two diagonals recovers its reverse. -/
theorem parallelogram_eq_of_le (h : ∀ a b : V,
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) (x y : V) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  refine le_antisymm (h x y) ?_
  have h' := h (x + y) (x - y)
  have hp : x + y + (x - y) = (2 : ℝ) • x := by rw [two_smul]; abel
  have hm : x + y - (x - y) = (2 : ℝ) • y := by rw [two_smul]; abel
  rw [hp, hm, norm_smul, norm_smul, Real.norm_ofNat] at h'
  linarith

/-- Nearly norm the two diagonals by smooth derivatives. Young's inequality
on each side bounds the sum of the two evaluations from above. -/
theorem ShiftedCrossingCost.parallelogram_le [FiniteDimensional ℝ V]
    (cost : ShiftedCrossingCost V) (x y : V) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  by_contra! h
  have side (z : V) (hz : ‖z‖ ≤ ‖x‖ + ‖y‖) : ‖z‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), (sq_le_sq₀ (norm_nonneg z) (by positivity)).mpr hz]
  have ht : 0 < ‖x + y‖ := by
    nlinarith [norm_nonneg (x + y), side _ (norm_sub_le x y)]
  have hu : 0 < ‖x - y‖ := by
    nlinarith [norm_nonneg (x - y), side _ (norm_add_le x y)]
  have : Nontrivial V := ⟨x + y, 0, norm_pos_iff.mp ht⟩
  let ε := (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 - 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) / 4
  have he : 0 < ε := by dsimp [ε]; linarith
  have approx (z : V) : ∃ f ∈ smoothNormDerivatives V, ‖z‖ ^ 2 - ε < ‖z‖ * f z := by
    obtain ⟨f, hf, hz⟩ := exists_smoothNormDerivative_gt (‖z‖ • z) (sub_lt_self _ he)
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg (norm_nonneg _), ← sq] at hz
    exact ⟨f, hf, hz⟩
  obtain ⟨f, ⟨p, hp, hf⟩, h₁⟩ := approx (x + y)
  obtain ⟨g, ⟨m, hm, hg⟩, h₂⟩ := approx (x - y)
  have bound (L : V →L[ℝ] ℝ) (z : V) : 4 * L z ≤ ‖L‖ ^ 2 + 4 * ‖z‖ ^ 2 := by
    nlinarith [(Real.le_norm_self (L z)).trans (L.le_opNorm z), sq_nonneg (‖L‖ - 2 * ‖z‖)]
  have hx := bound (‖x + y‖ • f + ‖x - y‖ • g) x
  have hy := bound (‖x + y‖ • f - ‖x - y‖ • g) y
  change 4 * (‖x + y‖ * f x + ‖x - y‖ * g x) ≤ _ at hx
  change 4 * (‖x + y‖ * f y - ‖x - y‖ * g y) ≤ _ at hy
  rw [map_add] at h₁
  rw [map_sub] at h₂
  dsimp [ε] at h₁ h₂
  linarith only [cost.smooth_dual hp hm hf hg ht hu, hx, hy, h₁, h₂]

/-- The two crossed placements force the norm to come from a real inner product. -/
public theorem ShiftedCrossingCost.innerProductSpace [FiniteDimensional ℝ V]
    (cost : ShiftedCrossingCost V) : Nonempty (InnerProductSpace ℝ V) :=
  ⟨InnerProductSpace.ofNorm ℝ fun a b ↦ by
    simpa [sq] using parallelogram_eq_of_le cost.parallelogram_le a b⟩

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
