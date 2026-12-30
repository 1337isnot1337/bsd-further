/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Mixed

/-!
# Scalar sums

Scalar and vector triangle inequality in logs; matrix-vector API.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft sum_soft)
open scoped Classical

namespace Tariff

variable {K X : Type} [Field K] (C : Tariff K)

lemma scalar_sum [Fintype X] (f : X → K) :
    C.scalar (∑ x, f x) ≤ soft (C.c + C.c) (fun x => C.scalar (f x)) := by
  by_cases h : C.arch
  · rw [C.c_arch h, add_halves, ← C.uncharge_strictMono.le_iff_le, C.uncharge_scalar,
      C.uncharge_soft]
    simpa only [C.uncharge_scalar] using C.abv.sum_le Finset.univ f
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  -- A nonempty ultrametric sum is bounded by one of its summands.
  obtain ⟨x, -, hx⟩ := (C.ultra h).finset_image_add_of_nonempty f Finset.univ_nonempty
  exact (C.charge_mono (C.abv.nonneg _) hx).trans
    (OAI.NumberTheory.ExtendedRiemannHypothesis.le_soft
      (add_nonneg C.c_nonneg C.c_nonneg) (fun x => C.scalar (f x)) x)

variable {I : Type} [Fintype I] [Finite X]

lemma mass_sum (f : I → X → K) :
    C.mass (∑ i, f i) ≤ soft (C.c + C.c) (fun i => C.mass (f i)) := by
  let := Fintype.ofFinite X
  simp_rw [C.mass_eq, Finset.sum_apply]
  exact (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun x => C.scalar_sum (fun i => f i x)).trans
    (soft_mix C.c_nonneg (le_add_of_nonneg_right C.c_nonneg) _)

end Tariff

section mv
variable {K X Y Z : Type} [Field K]

lemma mv_apply [Fintype X] (A : Matrix Y X K) (T : X → K) (y) :
    mv A T y = ∑ x, A y x * T x :=
  finsum_eq_sum_of_fintype _

lemma mv_eq_mulVec [Fintype X] (A : Matrix Y X K) (T : X → K) :
    mv A T = A.mulVec T :=
  funext (mv_apply A T)

@[simp] lemma mv_zero (A : Matrix Y X K) : mv A 0 = 0 := by ext; simp [mv]

@[simp] lemma zero_mv (T : X → K) : mv (0 : Matrix Y X K) T = 0 := by ext; simp [mv]

@[simp] lemma one_mv [Finite X] [DecidableEq X] (T : X → K) : mv 1 T = T := by
  let := Fintype.ofFinite X
  rw [mv_eq_mulVec, Matrix.one_mulVec]

/-- Matrix application as a linear map. -/
def mvLinear [Finite X] (A : Matrix Y X K) : (X → K) →ₗ[K] (Y → K) where
  toFun := mv A
  map_add' := by
    let := Fintype.ofFinite X
    simp [mv_eq_mulVec, Matrix.mulVec_add]
  map_smul' := by
    let := Fintype.ofFinite X
    simp [mv_eq_mulVec, Matrix.mulVec_smul]

lemma mv_sum [Finite X] (A : Matrix Y X K) (s : Finset Z) (f : Z → X → K) :
    mv A (∑ i ∈ s, f i) = ∑ i ∈ s, mv A (f i) :=
  map_sum (mvLinear A) ..

lemma mv_smul [Finite X] (A : Matrix Y X K) (a : K) (T) : mv A (a • T) = a • mv A T :=
  (mvLinear A).map_smul ..

end mv

namespace Tariff

variable {K X Y : Type} [Field K] (C : Tariff K) [Finite X]

lemma mass_single [DecidableEq X] (x : X) (a : K) : C.mass (Pi.single x a) = C.scalar a := by
  let := Fintype.ofFinite X
  rw [mass_eq, soft_single _ x, Pi.single_eq_same]
  intro y hy; simp [hy]

lemma marks_single [DecidableEq X] (s) (x : X) (a : K) :
    C.marks s (Pi.single x a) = C.scalar a + ↑(s x) := by
  let := Fintype.ofFinite X
  rw [marks_eq, soft_single _ x, Pi.single_eq_same]
  intro y hy; simp [hy]

lemma mass_smul (a : K) (T : X → K) :
    C.mass (a • T) = C.scalar a + C.mass T := by
  let := Fintype.ofFinite X
  simp_rw [mass_eq, Pi.smul_apply, smul_eq_mul, scalar_mul, soft_const_add]

lemma mass_tmul [Finite Y] (T : X → K) (U : Y → K) :
    C.mass (tmul T U) = C.mass T + C.mass U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [mass_eq, mass_eq, mass_eq, soft_prod]
  simp_rw [tmul, scalar_mul, soft_const_add, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]

lemma mass_equiv [Finite Y] (e : X ≃ Y) (T : Y → K) : C.mass (T ∘ e) = C.mass T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [mass_eq, mass_eq]; exact OAI.NumberTheory.ExtendedRiemannHypothesis.soft_equiv _ e (fun x => C.scalar (T x))

end Tariff

variable {K : Type} [Field K]

/-- With the sum of the factor scores, the marked mass of a finite tensor product
is the sum of the marked masses of its factors. -/
lemma Tariff.marks_tpi {I : Type} [Fintype I] {B : I → Type} [∀ i, Finite (B i)]
    (C : Tariff K) (t : ∀ i, B i → ℝ) (T : ∀ i, B i → K) :
    C.marks (fun y => ∑ i, t i (y i)) (tpi T) = ∑ i, C.marks (t i) (T i) := by
  let : ∀ i, Fintype (B i) := fun i => Fintype.ofFinite _
  simp_rw [C.marks_eq, sum_soft]
  refine soft_congr fun y => ?_
  rw [tpi_apply, C.scalar_prod, WithBot.coe_sum, Finset.sum_add_distrib]

/-- Unweighted tensor products have zero score on every factor. -/
lemma Tariff.mass_pi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (C : Tariff K) (T : ∀ i, A i → K) :
    C.mass (tpi T) = ∑ i, C.mass (T i) := by
  have zero : (fun y : ∀ i, A i => ∑ i, (0 : A i → ℝ) (y i)) = 0 := by
    funext y
    simp
  simpa only [zero, C.marks_zero_score] using C.marks_tpi (fun _ => 0) T

end OAI.NumberTheory.HeckeWeil.T
