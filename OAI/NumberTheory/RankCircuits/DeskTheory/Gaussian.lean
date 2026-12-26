/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.TensorRate.MeanWidth

/-
This code adapts `OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry`.
Credit goes to its authors and the Euclidean tensor references cited there,
particularly Spectral Books.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian

open MeasureTheory ProbabilityTheory Filter Topology OAI.NumberTheory.Transcendence
open TensorRate (width)
open scoped RealInnerProductSpace Classical

variable
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "μE" => (stdGaussian E)

lemma integ (x : E) : Integrable (fun g => ⟪x, g⟫) μE :=
  IsGaussian.integrable_dual μE (InnerProductSpace.toDual ℝ _ x)

lemma marginal (x : E) :
    (μE).map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian E)
      (InnerProductSpace.toDual ℝ _ x))

lemma projection_ae {x : E} (hx : x ≠ 0) : ∀ᵐ g ∂μE, ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp

variable {s : Finset E}

def support (s : Finset E) (g : E) := if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma support_eq (hs : s.Nonempty) : support s = TensorRate.DiagonalPrice.support s hs := by
  funext g
  simp only [support, dite_eq_left hs, TensorRate.DiagonalPrice.support, real_inner_comm]

lemma width_eq (s : Finset E) :
    width s = √(2 * Real.pi) * ∫ g, support s g ∂μE := by
  rcases s.eq_empty_or_nonempty with rfl|h
  · simp [support]
  rw [TensorRate.width_eq h, support_eq h]

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma support_one (x g : E) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins [DecidableEq E] (hs : s.Nonempty) (x g : E) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x : E} (hx : x ∈ s) (g : E) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

end

lemma integrable (s : Finset E) : Integrable (support s) μE := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp [show support (∅ : Finset E) = 0 from funext fun _ => by simp [support]]
  rw [support_eq hs]
  exact TensorRate.DiagonalPrice.integrable_support s hs

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma support_le (hs : s.Nonempty) (g : E) (b : ℝ) :
    support s g ≤ b ↔ ∀ x ∈ s, ⟪x,g⟫ ≤ b := by
  rw [support, dite_eq_left hs, Finset.sup'_le_iff]

lemma attains (hs : s.Nonempty) (g : E) :
    ∃ x ∈ s, support s g = ⟪x,g⟫ := by
  rw [support,dite_eq_left hs]
  exact Finset.exists_mem_eq_sup' hs _

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian
