/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.T.Core.Shift

/-!
# Calculus of marked norms and tensor columnToll

Reindexing, many factors (`toll_pi`), tensor operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (soft_equiv sum_soft)
open scoped Classical

variable {K X Y X' Y' : Type} [Field K] [Finite X] [Finite Y]
variable [Finite X'] [Finite Y']

namespace Tariff

variable (C : Tariff K)

lemma marks_reindex (e : X ≃ Y) (t : Y → ℝ) (T : Y → K) :
    C.marks (t ∘ e) (T ∘ e) = C.marks t T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [marks_eq, marks_eq]; exact OAI.NumberTheory.ExtendedRiemannHypothesis.soft_equiv C.c e (fun y => C.scalar (T y) + ↑(t y))

lemma toll_reindex (e : X ≃ X') (g : Y ≃ Y') (s : X' → ℝ) (t : Y' → ℝ) (A : Matrix Y' X' K) :
    C.columnToll (s ∘ e) (t ∘ g) (A.submatrix g e) = C.columnToll s t A := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [toll_eq, toll_eq, ← soft_equiv 0 e]
  refine soft_congr fun x => ?_
  exact congrArg (fun m : WithBot ℝ => ↑(-s (e x)) + m)
    (C.marks_reindex g t (fun y => A y (e x)))

lemma marks_project (s : X → ℝ) (B : Set X) (T) :
    C.marks s (B.indicator T) ≤ C.marks s T := by
  let := Fintype.ofFinite X
  rw [marks_eq, marks_eq]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun x => ?_
  by_cases hx : x ∈ B <;> simp [hx]

lemma mass_project (B : Set X) (T) : C.mass (B.indicator T) ≤ C.mass T := by
  simpa [marks_zero_score] using C.marks_project 0 B T

lemma marks_level {s : X → ℝ} {T : X → K} {a} (h : ∀ x, T x ≠ 0 → s x = a) :
    C.marks s T = C.mass T + ↑a := by
  let := Fintype.ofFinite X
  rw [marks_eq, mass_eq, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine soft_congr fun x => ?_
  by_cases hx : T x = 0
  · simp [hx]
  · rw [h x hx]

end Tariff

/-- Product matrix (many factors). -/
def tpiMat {I : Type} [Fintype I] {A B : I → Type} (M : ∀ i, Matrix (B i) (A i) K)
    : Matrix (∀ i, B i) (∀ i, A i) K :=
  Matrix.of fun y x => ∏ i, M i (y i) (x i)

/-- With the sum of the factor scores, the marked mass of a finite tensor product
is the sum of the marked masses of its factors. -/
lemma Tariff.marks_tpi {I : Type} [Fintype I] {B : I → Type} [∀ i, Finite (B i)]
    (C : Tariff K) (t : ∀ i, B i → ℝ) (T : ∀ i, B i → K) :
    C.marks (fun y => ∑ i, t i (y i)) (tpi T) = ∑ i, C.marks (t i) (T i) := by
  let : ∀ i, Fintype (B i) := fun i => Fintype.ofFinite _
  simp_rw [C.marks_eq, sum_soft]
  refine soft_congr fun y => ?_
  rw [tpi_apply, C.scalar_prod, WithBot.coe_sum, Finset.sum_add_distrib]

lemma Tariff.toll_pi {I : Type} [Fintype I] {A B : I → Type}
    [∀ i, Finite (A i)] [∀ i, Finite (B i)]
    (C : Tariff K) (s : ∀ i, A i → ℝ) (t : ∀ i, B i → ℝ) (M : ∀ i, Matrix (B i) (A i) K) :
    C.columnToll (fun x => ∑ i, s i (x i)) (fun y => ∑ i, t i (y i)) (tpiMat M) =
      ∑ i, C.columnToll (s i) (t i) (M i) := by
  let : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite _
  -- Maximize independently over the input columns, then factor each marked column.
  simp_rw [C.toll_eq, sum_soft]
  refine soft_congr fun x => ?_
  change _ + C.marks _ (tpi (fun i y => M i y (x i))) = _
  rw [C.marks_tpi, ← Finset.sum_neg_distrib, WithBot.coe_sum, Finset.sum_add_distrib]

variable {I : Type} [Fintype I] {A B : I → Type}

lemma IsLocal.pi {S : Type} {L : ∀ i, Layout S (A i)} {N : ∀ i, Layout S (B i)}
    {M : ∀ i, Matrix (B i) (A i) K} (h : ∀ i, IsLocal (L i) (N i) (M i)) :
    IsLocal (Layout.pi L) (Layout.pi N) (tpiMat M) := by
  simp only [IsLocal, tpiMat, Matrix.of_apply]
  exact Layout.pure_prod fun i _ =>
    (h i).raw.pull (M := (Layout.pi N).prod (Layout.pi L))
      (f := fun p => (p.1 i, p.2 i)) fun _ _ _ r => ⟨r.1 i, r.2 i⟩

lemma mv_pi [∀ i, Finite (A i)] (M : ∀ i, Matrix (B i) (A i) K) (T) :
    mv (tpiMat M) (tpi T) = tpi (fun i => mv (M i) (T i)) := by
  let : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite _
  ext
  simp [tpiMat, mv_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

end OAI.NumberTheory.HeckeWeil.T
