/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Rail.Basic
public import OAI.NumberTheory.RankCircuits.Window.Heat.Pair
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

lemma denseAngle {θ : ℝ} (h : Irrational (θ / π)) :
    DenseRange (fun n : ℕ => n • (θ : Angle)) := by
  have : Fact (0 < 2*π) := ⟨by positivity⟩
  change DenseRange (fun n : ℕ => n • (θ : AddCircle (2*π)))
  apply denseRange_zsmul_iff_nsmul.mp
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  rw [mul_comm, ← div_div]
  exact_mod_cast h.div_natCast (by decide : 2 ≠ 0)

/-- On a finite strip, the velocity has the product Gaussian law scaled by
the strip volume whenever the rotation angle is an irrational multiple of π. -/
lemma Rail.strip_velocity {d θ : ℝ} (R : Rail d θ) (hirr : Irrational (θ / π))
    {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    (R.strip s).map Prod.snd = volume s • (gauss.prod gauss) := by
  have := isFiniteMeasure_restrict.mpr hf
  have := R.strip_finite hs hf
  have := (gauss.prod gauss).smul_finite hf
  apply char₂_ext
  intro x y
  -- On each circle of frequencies the characteristic function is constant
  -- on the rotation orbit. Continuity extends the value to the whole circle.
  let w : ℂ := ⟨x, y⟩
  let I (φ : Angle) := ∫ z, phase (‖w‖ * (φ.cos * z.2.1 + φ.sin * z.2.2)) ∂R.strip s
  have hc := Angle.continuous_cos
  have hsine := Angle.continuous_sin
  have cont : Continuous I :=
    continuous_of_dominated (by fun_prop)
      (fun _ => .of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
      (integrable_const _) (.of_forall fun _ => by fun_prop)
  have circle (φ : Angle) : I φ = (volume s).toReal • (exp (-‖w‖ ^ 2) : ℂ) := by
    refine (denseAngle hirr).induction_on φ (isClosed_eq cont continuous_const) ?_
    intro n
    rw [← Angle.natCast_mul_eq_nsmul]
    have h := int_map (R.strip_rot hs n) (fun v => phase (‖w‖ * v.2)) (by fun_prop)
    rw [integral_fun_snd (fun t => phase (‖w‖ * t)), gauss_phase, measureReal_def,
      Measure.restrict_apply_univ] at h
    exact h
  rw [char₂_map measurable_snd, char₂, integral_smul_measure]
  change _ = (volume s).toReal • char₂ (gauss.prod gauss) x y
  rw [gauss_prod_char]
  have h := circle w.arg
  simp only [I, Angle.cos_coe, Angle.sin_coe, mul_add, ← mul_assoc,
    Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, Complex.sq_norm,
    Complex.normSq_apply, ← sq, w] at h
  exact h

lemma Rail.strip_gaussian {d θ : ℝ} (R : Rail d θ) (hirr : Irrational (θ / π))
    {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    R.strip s = (volume.restrict s).prod (gauss.prod gauss) := by
  -- Test on rectangles by restricting the strip once more.
  symm
  apply Measure.prod_eq
  intro u v hu hv
  have finite : volume (u ∩ s) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt hf.lt_top).ne
  have h := R.strip_velocity hirr (hu.inter hs) finite
  rw [strip, Measure.restrict_apply (hu.prod hv), Measure.restrict_apply hu,
    Set.prod_eq, Set.inter_assoc, Set.inter_left_comm, ← Set.preimage_inter,
    ← Measure.restrict_apply (measurable_snd hv)]
  rw [← Measure.map_apply measurable_snd hv]
  exact congrArg (fun μ : Measure (ℝ × ℝ) => μ v) h

end OAI.NumberTheory.RankCircuits.Window
