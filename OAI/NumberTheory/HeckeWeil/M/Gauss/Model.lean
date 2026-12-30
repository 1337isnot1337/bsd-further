/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Centered

/-! Centered Gaussian model on coordinate space, given its law on linear forms. Also
deducing this from marginal laws on cone. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M.Gauss

open ProbabilityTheory MeasureTheory Real Filter Set

variable {ι : Type*}

/-- Outcome type. -/
abbrev Sample (ι : Type*) := ι → ℝ

/-- Span of coordinate functions. -/
def rvSpan (ι : Type*) : Submodule ℝ (Sample ι → ℝ) := Submodule.span ℝ (range fun i ω => ω i)

/-- Linear forms in model outcomes. -/
def RV (ι : Type*) := ↥(rvSpan ι)

instance : AddCommGroup (RV ι) := inferInstanceAs (AddCommGroup (rvSpan ι))

instance : Module ℝ (RV ι) := inferInstanceAs (Module ℝ (rvSpan ι))

/-- Evaluation at one outcome. -/
def RV.eval (X : RV ι) (ω : Sample ι) : ℝ := X.val ω

instance : CoeFun (RV ι) (fun _ => Sample ι → ℝ) := ⟨RV.eval⟩

/-- Coordinate projection as linear form. -/
def coord (i : ι) : RV ι := ⟨_, Submodule.subset_span (mem_range_self i)⟩

namespace RV

@[simp] lemma coord_eval (i : ι) (ω : Sample ι) : coord i ω = ω i := rfl

variable (X Y : RV ι) (r : ℝ) (ω : Sample ι)

@[simp] lemma zero_eval : (0 : RV ι) ω = 0 := rfl

@[simp] lemma add_eval : (X + Y) ω = X ω + Y ω := rfl

@[simp] lemma sub_eval : (X - Y) ω = X ω - Y ω := rfl

@[simp] lemma neg_eval : (-X) ω = -X ω := rfl

@[simp] lemma smul_eval : (r • X) ω = r * X ω := rfl

/-- The inclusion of linear forms into functions preserves finite sums. -/
lemma eval_sum {α : Type*} (A : Finset α) (f : α → RV ι) :
    ⇑(∑ i ∈ A, f i) = ∑ i ∈ A, ⇑(f i) :=
  map_sum (rvSpan ι).subtype f A

@[simp] lemma sum_eval {α : Type*} (A : Finset α) (f : α → RV ι) :
    (∑ i ∈ A, f i) ω = ∑ i ∈ A, f i ω := by
  rw [eval_sum, Finset.sum_apply]

@[elab_as_elim]
lemma induction {p : RV ι → Prop}
    (coord : ∀ i : ι, p (coord i))
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (r : ℝ) x, p x → p (r • x))
    (X : RV ι) : p X := by
  refine Submodule.span_induction (p := fun x hx => p ⟨x, hx⟩) ?_ zero
    (fun _ _ hx hy => add ⟨_, hx⟩ ⟨_, hy⟩) (fun r _ hx => smul r ⟨_, hx⟩) X.property
  rintro _ ⟨i, rfl⟩
  exact coord i

@[fun_prop]
lemma measurable : Measurable X := by
  induction X using induction with
  | coord i => exact measurable_pi_apply i
  | zero => exact measurable_const
  | add x y hx hy => exact hx.add hy
  | smul r x hx => exact measurable_const.mul hx

end RV

/--
Joint centered Gaussian law, specified via finite linear combinations of coordinates.
Use product σ-algebra even with many coordinates.
-/
structure Model (ι : Type*) where
  P : Measure (Sample ι)
  prob : IsProbabilityMeasure P
  normal : ∀ X : RV ι, Centered P X

attribute [instance] Model.prob

namespace Model

/-- Constructing from cone closure a.e. of coordinate family. -/
lemma cone {P : Measure (Sample ι)}
    (normal : ∀ i, Centered P (fun ω => ω i))
    (zero : ∃ i, ∀ᵐ ω ∂P, ω i = 0)
    (add : ∀ i j, ∃ k, ∀ᵐ ω ∂P, ω k = ω i + ω j)
    (mul : ∀ i (s : ℝ), 0 ≤ s → ∃ j, ∀ᵐ ω ∂P, ω j = s * ω i)
    (X : RV ι) : Centered P X := by
  obtain ⟨z, _⟩ := zero
  -- Split each coefficient into its positive and negative parts, then add
  -- the two groups separately to write the form as a difference of coordinates.
  obtain ⟨i, j, e⟩ : ∃ i j, ∀ᵐ ω ∂P, ω i - ω j = X ω := by
    refine Submodule.closure_induction
      (p := fun (f : Sample ι → ℝ) _ => ∃ i j, ∀ᵐ ω ∂P, ω i - ω j = f ω) ?_ ?_ ?_ X.property
    · exact ⟨z, z, Eventually.of_forall fun ω => sub_self _⟩
    · rintro _ _ _ _ ⟨i, j, h⟩ ⟨k, l, g⟩
      obtain ⟨a, e⟩ := add i k
      obtain ⟨b, f⟩ := add j l
      refine ⟨a, b, ?_⟩
      filter_upwards [h, g, e, f] with ω h g e f
      rw [Pi.add_apply, ← h, ← g, e, f, add_sub_add_comm]
    · rintro r _ ⟨i, rfl⟩
      obtain ⟨a, ha⟩ := mul i r⁺ (posPart_nonneg r)
      obtain ⟨b, hb⟩ := mul i r⁻ (negPart_nonneg r)
      refine ⟨a, b, ?_⟩
      filter_upwards [ha, hb] with ω ha hb
      change ω a - ω b = r * ω i
      rw [ha, hb, ← sub_mul, posPart_sub_negPart]
  -- Analytic continuation.
  refine ((normal i).sub_of_add (normal j) ?_).congr e
  intro s hs
  obtain ⟨k, h⟩ := mul j s hs
  obtain ⟨l, g⟩ := add i k
  apply (normal l).congr
  filter_upwards [g, h] with ω g h using g.trans (congrArg (ω i + ·) h)

variable (S : Model ι) (X Y Z : RV ι) (r : ℝ)

/-- Covariance of two linear forms in the model. -/
def c : ℝ := cov[X, Y; S.P]

lemma L2 : MemLp X 2 S.P := (S.normal X).gaussian.memLp_two

lemma symm : S.c X Y = S.c Y X := covariance_comm X Y

@[simp] lemma c_zero_left : S.c 0 Z = 0 :=
  covariance_zero_left

@[simp] lemma c_neg_left : S.c (-X) Z = -S.c X Z :=
  covariance_neg_left

@[simp] lemma c_smul_left : S.c (r • X) Z = r * S.c X Z :=
  covariance_smul_left r

@[simp] lemma c_add_left : S.c (X + Y) Z = S.c X Z + S.c Y Z :=
  covariance_add_left (S.L2 X) (S.L2 Y) (S.L2 Z)

@[simp] lemma c_sub_left : S.c (X - Y) Z = S.c X Z - S.c Y Z :=
  covariance_sub_left (S.L2 X) (S.L2 Y) (S.L2 Z)

@[simp] lemma c_sum_left {α : Type*} (A : Finset α) (f : α → RV ι) :
    S.c (∑ i ∈ A, f i) Z = ∑ i ∈ A, S.c (f i) Z := by
  rw [c, RV.eval_sum]
  exact covariance_sum_left' (fun i _ => S.L2 (f i)) (S.L2 Z)

@[simp] lemma c_neg_right : S.c Z (-X) = -S.c Z X :=
  covariance_neg_right

@[simp] lemma c_smul_right : S.c Z (r • X) = r * S.c Z X :=
  covariance_smul_right r

@[simp] lemma c_add_right : S.c Z (X + Y) = S.c Z X + S.c Z Y :=
  covariance_add_right (S.L2 Z) (S.L2 X) (S.L2 Y)

@[simp] lemma c_sub_right : S.c Z (X - Y) = S.c Z X - S.c Z Y :=
  covariance_sub_right (S.L2 Z) (S.L2 X) (S.L2 Y)

@[simp] lemma c_sum_right {α : Type*} (A : Finset α) (f : α → RV ι) :
    S.c Z (∑ i ∈ A, f i) = ∑ i ∈ A, S.c Z (f i) := by
  rw [c, RV.eval_sum]
  exact covariance_sum_right' (fun i _ => S.L2 (f i)) (S.L2 Z)

lemma variance_eq : Var[X; S.P] = S.c X X :=
  (covariance_self X.measurable.aemeasurable).symm

lemma mean : ∫ ω, X ω ∂S.P = 0 := (S.normal X).mean

lemma law : HasLaw X (gaussianReal 0 (S.c X X).toNNReal) S.P := by
  rw [← S.variance_eq]
  exact (S.normal X).law

lemma mgf_eq : mgf X S.P r = exp (S.c X X * r ^ 2 / 2) := by
  rw [(S.normal X).mgf_eq, S.variance_eq]

lemma moment_eq : ∫ ω, X ω * Y ω ∂S.P = S.c X Y := by
  simp [c, covariance, mean]

lemma zero_ae (h : S.c X X = 0) : ∀ᵐ ω ∂S.P, X ω = 0 := by
  rw [← S.mean X]
  exact ae_eq_integral_of_variance_eq_zero (S.L2 X) ((S.variance_eq X).trans h)

section TailBounds

variable {A : Set (Sample ι)}

lemma chernoff {u : ℝ} (high : ∀ ω ∈ A, S.c X X / 2 - X ω ≤ u) :
    S.P.real A ≤ exp u := by
  -- Use the scalar Chernoff bound at parameter one on the containing half-line.
  have inc : A ⊆ {ω | S.c X X / 2 - u ≤ X ω} :=
    fun ω hω => sub_le_comm.mp (high ω hω)
  refine (measureReal_mono inc).trans ?_
  refine (measure_ge_le_exp_mul_mgf _ zero_le_one ((S.normal X).exp_int 1)).trans_eq ?_
  rw [mgf_eq, ← exp_add]
  congr 1
  ring

lemma chernoff_at {a v : ℝ} (a0 : 0 ≤ a) (v0 : 0 < v)
    (var : S.c X X ≤ v) (high : ∀ ω ∈ A, a ≤ X ω) :
    S.P.real A ≤ exp (-a ^ 2 / (2 * v)) := by
  have hv : Var[X; S.P] ≤ v := (S.variance_eq X).trans_le var
  have tail := ((S.normal X).subgaussian hv).measure_ge_le a0
  rw [coe_toNNReal _ v0.le] at tail
  have inc : A ⊆ {ω | a ≤ X ω} := fun ω => high ω
  exact (measureReal_mono inc).trans tail

lemma chernoff_abs {a v : ℝ} (a0 : 0 ≤ a) (v0 : 0 < v)
    (var : S.c X X ≤ v) (high : ∀ ω ∈ A, a ≤ |X ω|) :
    S.P.real A ≤ 2 * exp (-a ^ 2 / (2 * v)) := by
  rw [two_mul]
  have h : A ⊆ {ω | a ≤ X ω} ∪ {ω | a ≤ (-X) ω} :=
    fun ω hw => le_sup_iff.mp (high ω hw)
  refine (measureReal_mono h).trans ((measureReal_union_le ..).trans ?_)
  exact add_le_add
    (S.chernoff_at X a0 v0 var (fun _ h => h))
    (S.chernoff_at (-X) a0 v0 (by simpa) (fun _ h => h))

end TailBounds

end Model
end OAI.NumberTheory.HeckeWeil.M.Gauss
