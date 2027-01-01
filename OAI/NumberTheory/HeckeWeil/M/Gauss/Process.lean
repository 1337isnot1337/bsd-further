/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Model
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.MeasureTheory.Function.L2Space
import OAI.NumberTheory.GramExtension

/-! Families: uniqueness from laws of scalar linear combinations. Gaussian process law. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M.Gauss

open ProbabilityTheory MeasureTheory

variable {ι κ J : Type*}

open scoped Classical in
/-- A functional on a finite subfamily has coefficients given by its values
on the coordinate vectors. The same coefficients work for every family. -/
private lemma map_projection (P : Measure (Sample ι)) (X : J → RV ι) (I : Finset J)
    (L : StrongDual ℝ (I → ℝ)) :
    (P.map (fun ω => I.restrict (fun j => X j ω))).map L =
      P.map (RV.eval (∑ j : I, (L fun k => if j = k then 1 else 0) • X j)) := by
  have m : Measurable (fun ω => I.restrict (fun j => X j ω)) :=
    .of_eval fun j => (X j).measurable
  rw [Measure.map_map L.continuous.measurable m]
  congr 1
  funext ω
  change L (fun j : I => X j ω) = _
  simpa [mul_comm] using
    L.toLinearMap.pi_apply_eq_sum_univ (fun j : I => X j ω)

/-- Test the law of a family by the laws of its finite linear combinations. -/
lemma family_ext {P : Measure (Sample ι)} {Q : Measure (Sample κ)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (X : J → RV ι) (Y : J → RV κ)
    (h : ∀ (I : Finset J) (a : I → ℝ),
      P.map (RV.eval (∑ j : I, a j • X j)) = Q.map (RV.eval (∑ j : I, a j • Y j))) :
    IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) P Q := by
  have mx : Measurable (fun ω i => X i ω) := by fun_prop
  have my : Measurable (fun ω i => Y i ω) := by fun_prop
  refine ⟨mx.aemeasurable, my.aemeasurable, ?_⟩
  apply (isProjectiveLimit_map (P := P) (X := fun i => ⇑(X i)) mx.aemeasurable).unique
  intro I
  rw [isProjectiveLimit_map (P := Q) (X := fun i => ⇑(Y i)) my.aemeasurable I]
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    map_projection Q Y I L, map_projection P X I L, h]

lemma sample_ext_RV {P Q : Measure (Sample ι)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ X : RV ι, P.map X = Q.map X) :
    P = Q := by
  have e := family_ext (P := P) (Q := Q) coord coord (fun _ _ => h _)
  simpa using e.map_eq

namespace Model

variable (S : Model ι)

lemma process (X : J → RV ι) : IsGaussianProcess (fun j => (X j : Sample ι → ℝ)) S.P := by
  refine ⟨fun I => ⟨.of_eval (fun j => (X j).measurable.aemeasurable), ?_⟩⟩
  apply isGaussian_of_isGaussian_map
  intro L
  rw [map_projection S.P X I L]
  exact (S.normal _).gaussian.isGaussian_map

/-- Families of observables have identical law if covariances match. -/
lemma families (T : Model κ) (X : J → RV ι) (Y : J → RV κ)
    (h : ∀ i j, S.c (X i) (X j) = T.c (Y i) (Y j)) :
    IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) S.P T.P := by
  apply family_ext X Y
  intro I a
  rw [(S.law _).map_eq, (T.law _).map_eq]
  simp [h]

open scoped RealInnerProductSpace

/-- The L² class of an observable identifies forms equal almost everywhere. -/
def toL2 (X : RV ι) : Lp ℝ 2 S.P := (S.L2 X).toLp X

lemma inner_toL2 (X Y : RV ι) : ⟪S.toL2 X, S.toL2 Y⟫ = S.c X Y := by
  rw [← S.moment_eq, toL2, toL2, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(S.L2 X).coeFn_toLp, (S.L2 Y).coeFn_toLp] with ω hx hy
  rw [Real.inner_apply, hx, hy]

/-- It suffices to test covariances against a subfamily spanning the source
observables in L², provided the target variances are no larger. -/
lemma families_of_mixed {K : Type*} (T : Model κ) (X : J → RV ι) (Y : J → RV κ)
    (e : K → J)
    (hs : Submodule.span ℝ (Set.range ((S.toL2 ∘ X) ∘ e)) =
      Submodule.span ℝ (Set.range (S.toL2 ∘ X)))
    (mixed : ∀ i j, S.c (X i) (X (e j)) = T.c (Y i) (Y (e j)))
    (bound : ∀ i, T.c (Y i) (Y i) ≤ S.c (X i) (X i)) :
    IdentDistrib (fun ω i => X i ω) (fun ω i => Y i ω) S.P T.P := by
  have gram (i j) : ⟪T.toL2 (Y i), T.toL2 (Y (e j))⟫ =
      ⟪S.toL2 (X i), S.toL2 (X (e j))⟫ := by
    rw [T.inner_toL2, S.inner_toL2, mixed]
  have norms (i) : ‖T.toL2 (Y i)‖ ≤ ‖S.toL2 (X i)‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, T.inner_toL2, S.inner_toL2]
    exact Real.sqrt_le_sqrt (bound i)
  apply S.families T X Y
  intro i j
  rw [← S.inner_toL2, ← T.inner_toL2]
  exact (gram_eq_of_span_eq (S.toL2 ∘ X) (T.toL2 ∘ Y) e hs gram norms i j).symm

lemma indep {K : Type*} (X : J → RV ι) (Y : K → RV ι)
    (h : ∀ i j, S.c (X i) (Y j) = 0) :
    (fun ω i => X i ω) ⟂ᵢ[S.P] (fun ω j => Y j ω) := by
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero ?_ (by fun_prop) (by fun_prop) h
  convert! S.process (Sum.elim X Y) using 1
  funext i
  cases i <;> rfl

end Model
end OAI.NumberTheory.HeckeWeil.M.Gauss
