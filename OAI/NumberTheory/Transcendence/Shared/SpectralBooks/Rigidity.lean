/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-! # Inner product rigidity

Maximize the ratio in the parallelogram inequality on the plane spanned by the
two vectors. Translating `a` and `b` a short way along `-(a + b)` shortens
the sum diagonal and preserves the difference. Replacing `b` by `-b` exchanges
the two diagonals. The two moves contradict shifted crossing unless the optimal
ratio is one.
-/

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
The limiting cost inequality for two shifted crossing factorizations, with arbitrary
centers on the two cuts. Each displayed cost accounts for one half of its symmetric placement.
-/
@[expose]
public def ShiftedCrossingCost (E : Type*) [NormedAddCommGroup E] : Prop :=
  ∀ (x y : E),
    ‖x‖ = 1 → ‖y‖ = 1
      → ∀ t u δ : ℝ,
        0 < t → 0 < u → -(t ^ 2 + u ^ 2) < δ → δ < t ^ 2 + u ^ 2
          → ∀ p m : E,
            t + u
              ≤ max (t * ‖x - p‖ + u * ‖y - p‖ + ‖p‖ * Real.sqrt (t ^ 2 + u ^ 2 + δ))
                (t * ‖x - m‖ + u * ‖-y - m‖ + ‖m‖ * Real.sqrt (t ^ 2 + u ^ 2 - δ))

/-- The extra cost of moving a center is bounded by the change in squared norm
of the corresponding endpoint. Both endpoints use the same scale M. -/
private lemma move (a p : E) (ha : a ≠ 0) {M : ℝ} (hm : ‖a‖ ≤ M) :
    2 * M * (‖a‖ * ‖‖a‖⁻¹ • a - p‖ - ‖a‖) ≤ ‖a - M • p‖ ^ 2 - ‖a‖ ^ 2 := by
  have h : M * ‖‖a‖⁻¹ • a - p‖ ≤ (M - ‖a‖) + ‖a - M • p‖ := by
    rw [← norm_smul_of_nonneg (le_trans (norm_nonneg _) hm), smul_sub,
      show M • (‖a‖⁻¹ • a) - M • p = (M - ‖a‖) • (‖a‖⁻¹ • a) + (a - M • p) by
        rw [sub_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr ha)]; abel]
    apply (norm_add_le ..).trans
    rw [norm_smul_of_nonneg (sub_nonneg.mpr hm), norm_smul_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), mul_one]
  nlinarith only [mul_le_mul_of_nonneg_left h (norm_nonneg a), sq_nonneg (‖a - M • p‖ - ‖a‖)]

private def Bound (E : Type*) [NormedAddCommGroup E] (K : ℝ) :=
  ∀ a b : E, 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ K * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2)

/-- At an extremal pair with ratio w² > 1, shrink the sum diagonal by 1/w. -/
private lemma cheaper {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (hs : a + b ≠ 0)
    {w : ℝ} (hw : 1 < w) (h : Bound E (w ^ 2))
    (eq : 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) = w ^ 2 * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2)) :
    ∃ p : E, ‖a‖ * ‖‖a‖⁻¹ • a - p‖ + ‖b‖ * ‖‖b‖⁻¹ • b - p‖ + ‖p‖ * (w * ‖a + b‖)
      < ‖a‖ + ‖b‖ := by
  let M := ‖a‖ + ‖b‖
  have hM : 0 < M := add_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  have hw0 : 0 < w := by linarith
  let c := (w - 1) / (2 * w)
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  have ec : 2 * w * c = w - 1 := mul_div_cancel₀ _ (by positivity)
  let p := (c / M) • (a + b)
  have ep : M • p = c • (a + b) := by
    unfold p
    rw [smul_smul, mul_div_cancel₀ _ hM.ne']
  have en : M * ‖p‖ = c * ‖a + b‖ := by
    rw [← norm_smul_of_nonneg hM.le, ep, norm_smul_of_nonneg hc.le]
  have bd := h (a - M • p) (b - M • p)
  rw [show a - M • p + (b - M • p) = (1 - 2 * c) • (a + b) by rw [ep]; module,
    show a - M • p - (b - M • p) = a - b by abel,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at bd
  have ea := move a p ha (M := M) (le_add_of_nonneg_right (norm_nonneg b))
  have eb := move b p hb (M := M) (le_add_of_nonneg_left (norm_nonneg a))
  refine ⟨p, lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ 4 * M)⟩
  have gap := mul_pos (sq_pos_of_pos (sub_pos.mpr hw)) (sq_pos_of_pos (norm_pos_iff.mpr hs))
  -- After scaling by 4M, the saving is at least (w - 1)² times the squared diagonal.
  linear_combination 2 * ea + 2 * eb + bd - eq + 4 * w * ‖a + b‖ * en +
    (2 * w * c - w + 1) * ‖a + b‖ ^ 2 * ec + gap

/-- The best constant is attained by homogeneity and compactness. -/
private lemma extremal [FiniteDimensional ℝ E] {x y : E}
    (bad : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 < 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :
    ∃ (a b : E) (w : ℝ), 1 < w ∧ Bound E (w ^ 2) ∧
      2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) = w ^ 2 * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) ∧
      ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 < 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  let D (z : E × E) := ‖z.1 + z.2‖ ^ 2 + ‖z.1 - z.2‖ ^ 2
  let R (z : E × E) := 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / D z
  have pos (z : E × E) (hz : z ≠ 0) : 0 < D z := by
    by_cases h : z.1 - z.2 = 0
    · have h₀ : z.2 ≠ 0 := fun he => hz (Prod.ext ((sub_eq_zero.mp h).trans he) he)
      simp [D, sub_eq_zero.mp h, ← two_smul ℝ, norm_smul, h₀]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))
  have ne (z : E × E) (hz : z ∈ Metric.sphere 0 1) : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hxy : (x, y) ≠ (0 : E × E) := by
    simp only [Prod.mk_eq_zero, ne_eq]
    rintro ⟨rfl, rfl⟩
    simp at bad
  have sphere (z : E × E) (hz : z ≠ 0) : ‖z‖⁻¹ • z ∈ Metric.sphere 0 1 := by
    simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜 := ℝ) hz
  have cont : ContinuousOn R (Metric.sphere 0 1) :=
    ContinuousOn.div (by fun_prop) (by unfold D; fun_prop) fun z hz => (pos z (ne z hz)).ne'
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : E × E) 1).exists_isMaxOn
    ⟨_, sphere _ hxy⟩ cont
  have ub (v : E × E) (hv : v ≠ 0) : R v ≤ R z := by
    have hm := hmax (sphere _ hv)
    change R _ ≤ R z at hm
    convert hm using 1
    simp only [R, D, Prod.smul_fst, Prod.smul_snd, ← smul_add, ← smul_sub,
      norm_smul, mul_pow]
    have hi := norm_ne_zero_iff.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))
    rw [← mul_add, ← mul_add, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 2 hi)]
  have hw : 1 < R z := lt_of_lt_of_le ((one_lt_div (pos _ hxy)).mpr bad) (ub _ hxy)
  refine ⟨z.1, z.2, √(R z), by simpa using Real.sqrt_lt_sqrt (by norm_num) hw, ?_, ?_,
    (one_lt_div (pos _ (ne _ hz))).mp hw⟩
  · rw [Real.sq_sqrt (by linarith)]
    intro a b
    by_cases hab : (a, b) = (0 : E × E)
    · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.mp hab; simp
    exact (div_le_iff₀ (pos _ hab)).mp (ub _ hab)
  rw [Real.sq_sqrt (by linarith)]
  exact (div_mul_cancel₀ _ (pos z (ne z hz)).ne').symm

private lemma crossing_bound [FiniteDimensional ℝ E] (cost : ShiftedCrossingCost E) :
    Bound E 1 := by
  intro x y
  rw [one_mul]
  by_contra! bad
  obtain ⟨a, b, w, hw, h, eq, strict⟩ := extremal bad
  have ha : a ≠ 0 := by rintro rfl; simp [two_mul] at strict
  have hb : b ≠ 0 := by rintro rfl; simp [two_mul] at strict
  have hp : a + b ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he] at strict
    simp [← two_smul ℝ, norm_smul, sub_eq_add_neg] at strict
    linarith
  have hm : a - b ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at strict
    simp [← two_smul ℝ, norm_smul] at strict
    linarith
  -- The second placement is the first with the other endpoint reversed.
  obtain ⟨p, ep⟩ := cheaper ha hb hp hw h eq
  obtain ⟨m, em⟩ := cheaper ha (neg_ne_zero.mpr hb) (by rwa [← sub_eq_add_neg]) hw h
    (by simpa [sub_neg_eq_add, ← sub_eq_add_neg, add_comm] using eq)
  -- Spend the available squared prices in proportion to the squared diagonals.
  let δ := (w * ‖a + b‖) ^ 2 - (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have plus : ‖a‖ ^ 2 + ‖b‖ ^ 2 + δ = (w * ‖a + b‖) ^ 2 := by unfold δ; ring
  have minus : ‖a‖ ^ 2 + ‖b‖ ^ 2 - δ = (w * ‖a - b‖) ^ 2 := by unfold δ; linear_combination eq
  have hw₀ : 0 < w := by linarith
  have pp := sq_pos_of_pos (mul_pos hw₀ (norm_pos_iff.mpr hp))
  have pm := sq_pos_of_pos (mul_pos hw₀ (norm_pos_iff.mpr hm))
  have hc := cost _ _ (norm_smul_inv_norm (𝕜 := ℝ) ha) (norm_smul_inv_norm (𝕜 := ℝ) hb)
    _ _ δ (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb) (by linarith) (by linarith) p m
  rw [plus, minus, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hc
  simp only [norm_neg, smul_neg, ← sub_eq_add_neg] at em
  exact (not_lt_of_ge hc) (max_lt ep em)

/-- The two crossed placements force the norm to come from a real inner product,
even in infinite dimensions. All centers can be chosen in the plane of the pair. -/
public theorem ShiftedCrossingCost.innerProductSpace (cost : ShiftedCrossingCost E) :
    Nonempty (InnerProductSpace ℝ E) := by
  refine ⟨InnerProductSpace.ofNorm ℝ fun a b ↦ ?_⟩
  let V := Submodule.span ℝ ({a, b} : Set E)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (by simp)
  have hc : ShiftedCrossingCost V :=
    fun x y hx hy t u δ ht hu hl hr p m =>
      cost x.val y.val hx hy t u δ ht hu hl hr p.val m.val
  let x : V := ⟨a, Submodule.subset_span (by simp)⟩
  let y : V := ⟨b, Submodule.subset_span (by simp)⟩
  have h := crossing_bound hc (x + y) (x - y)
  rw [show x + y + (x - y) = (2 : ℝ) • x by rw [two_smul]; abel,
    show x + y - (x - y) = (2 : ℝ) • y by rw [two_smul]; abel,
    norm_smul, norm_smul, Real.norm_ofNat] at h
  change ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖)
  linarith only [h, crossing_bound hc x y]

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
