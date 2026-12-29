/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Frobenius geometry

The topology we use on finitary matrices is the Frobenius one.
Matrix product and trace of product are bounded bilinear maps;
trace by itself is continuous in finite dimensions (or restricted to
matrices supported on a fixed finite set of rows etc.).
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ γ δ : Type}

open scoped RealInnerProductSpace

section InnerProductSpace

instance : Inner ℝ (QMat ι κ) := ⟨fun A B => (A * B.adj).tr⟩

theorem inner_def (A B : QMat ι κ) : ⟪A, B⟫ = (A * B.adj).tr := rfl

variable {A : QMat ι κ} {s : Finset ι} {t : Finset κ}

theorem inner_eq_sum (hs : A.Rows s) (ht : A.Cols t) (B : QMat ι κ)
    : ⟪A, B⟫ = ∑ i ∈ s, ∑ j ∈ t, ⟪A i j, B i j⟫ := by
  rw [inner_def, tr_of_rows (hs.mul _)]
  simp only [mul_apply_of_cols ht, adj_apply, re_sum, Quaternion.inner_def]

theorem inner_self_eq_sum (hs : A.Rows s) (ht : A.Cols t)
    : ⟪A, A⟫ = ∑ i ∈ s, ∑ j ∈ t, ‖A i j‖ ^ 2 := by
  rw [inner_eq_sum hs ht]
  simp only [real_inner_self_eq_norm_sq]

theorem inner_self_nonneg' (A : QMat ι κ) : 0 ≤ ⟪A, A⟫ := by
  obtain ⟨s, hs⟩ := A.exists_rows
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [inner_self_eq_sum hs ht]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

open Filter in
theorem entry_le' (A : QMat ι κ) (i j) : ‖A i j‖ ^ 2 ≤ ⟪A, A⟫ := by
  obtain ⟨s, hs, hi⟩ := (A.eventually_rows.and (eventually_finset_mem_atTop i)).exists
  obtain ⟨t, ht, hj⟩ := (A.eventually_cols.and (eventually_finset_mem_atTop j)).exists
  rw [inner_self_eq_sum hs ht, ← Finset.sum_product']
  exact Finset.single_le_sum (f := fun p : ι × κ => ‖A p.1 p.2‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_product.mpr ⟨hi, hj⟩ : (i, j) ∈ s ×ˢ t)

/-- Frobenius geometry data. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (QMat ι κ) where
  conj_inner_symm A B := by
    change ⟪B, A⟫ = ⟪A, B⟫
    rw [inner_def, inner_def, ← tr_adj, adj_mul, adj_adj]
  add_left _ _ _ := by simp only [inner_def, add_mul, tr_add]
  smul_left _ _ _ := by simp only [inner_def, smul_mul, tr_smul]; rfl
  re_inner_nonneg := inner_self_nonneg'
  definite A h := by
    refine QMat.ext fun i j => ?_
    have hs := (entry_le' A i j).trans_eq h
    have : ‖A i j‖ ^ 2 = 0 := hs.antisymm (sq_nonneg _)
    simpa using this

instance : NormedAddCommGroup (QMat ι κ) := innerCore.toNormedAddCommGroup

instance : InnerProductSpace ℝ (QMat ι κ) := .ofCore innerCore.toCore

theorem norm_sq_eq_sum (hs : A.Rows s) (ht : A.Cols t)
    : ‖A‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ t, ‖A i j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_self_eq_sum hs ht]

theorem norm_entry_le (A : QMat ι κ) (i j) : ‖A i j‖ ≤ ‖A‖ := by
  have h := entry_le' A i j
  rw [real_inner_self_eq_norm_sq] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

end InnerProductSpace

section Norm

theorem inner_eq_tr (A B : QMat ι κ) : ⟪A, B⟫ = (A.adj * B).tr := by
  rw [real_inner_comm, inner_def, tr_mul_comm]

@[simp]
theorem tr_mul_self_adj (A : QMat ι κ) : (A * A.adj).tr = ‖A‖ ^ 2 := real_inner_self_eq_norm_sq A

@[simp]
theorem tr_adj_mul_self (A : QMat ι κ) : (A.adj * A).tr = ‖A‖ ^ 2 := by
  rw [tr_mul_comm, tr_mul_self_adj]

theorem inner_mul_left (A : QMat ι κ) (B : QMat κ γ) (C : QMat ι γ)
    : ⟪A * B, C⟫ = ⟪B, A.adj * C⟫ := by
  rw [inner_eq_tr, inner_eq_tr, adj_mul, mul_assoc]

theorem inner_mul_right (A : QMat ι κ) (B : QMat κ γ) (C : QMat ι γ)
    : ⟪A * B, C⟫ = ⟪A, C * B.adj⟫ := by
  rw [inner_def, inner_def, adj_mul, adj_adj, mul_assoc]

@[simp]
theorem inner_adj_adj (A B : QMat ι κ) : ⟪A.adj, B.adj⟫ = ⟪A, B⟫ := by
  rw [inner_def, inner_eq_tr A, adj_adj]

@[simp]
theorem norm_adj (A : QMat ι κ) : ‖A.adj‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, inner_adj_adj, real_inner_self_eq_norm_sq]

@[simp]
theorem adj_mul_self_eq_zero (A : QMat ι κ) : A.adj * A = 0 ↔ A = 0 := by
  constructor
  · intro h
    simpa using congrArg tr h
  · rintro rfl; simp

@[simp]
theorem mul_self_adj_eq_zero (A : QMat ι κ) : A * A.adj = 0 ↔ A = 0 := by
  constructor
  · intro h
    simpa using congrArg tr h
  · rintro rfl; simp

theorem abs_tr_mul_le (A : QMat ι κ) (B : QMat κ ι) : |(A * B).tr| ≤ ‖A‖ * ‖B‖ := by
  simpa only [inner_def, adj_adj, norm_adj] using abs_real_inner_le_norm A B.adj

@[simp]
theorem norm_single (i : ι) (j : κ) (q : ℍ) : ‖single i j q‖ = ‖q‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_sum (rows_single (Finset.mem_singleton_self i) _ _)
    (cols_single _ (Finset.mem_singleton_self j) _)]
  simp [single_apply]

@[simp]
theorem norm_unitRow (i : ι) : ‖unitRow i‖ = 1 := by simp [unitRow]

@[simp]
theorem norm_unitCol (i : ι) : ‖unitCol i‖ = 1 := by simp [unitCol]

@[simp]
theorem norm_scalar (q : ℍ) : ‖scalar q‖ = ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_sum (rows_univ _) (cols_univ _)]
  simp

theorem norm_sq_one [Finite ι] : ‖(1 : QMat ι ι)‖ ^ 2 = Nat.card ι := by
  rw [← tr_adj_mul_self, adj_one, one_mul, tr_one]

theorem norm_one [Finite ι] : ‖(1 : QMat ι ι)‖ = Real.sqrt (Nat.card ι) := by
  rw [← norm_sq_one, Real.sqrt_sq (norm_nonneg _)]

theorem abs_tr_le [Finite ι] (A : QMat ι ι) : |A.tr| ≤ Real.sqrt (Nat.card ι) * ‖A‖ := by
  simpa only [one_mul, norm_one] using abs_tr_mul_le (1 : QMat ι ι) A

theorem hermitian_unit {A : QMat Unit Unit} (h : A.adj = A) : A = A.tr • 1 := by
  have h₂ := self_add_adj_unit A
  rw [h, two_mul, add_smul] at h₂
  have he : (2 : ℝ) • A = (2 : ℝ) • A.tr • (1 : QMat Unit Unit) := by simpa only [two_smul] using h₂
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) he

theorem adj_mul_col (v : QCol ι) : v.adj * v = ‖v‖ ^ 2 • 1 := by
  rw [← tr_adj_mul_self]
  exact hermitian_unit (by simp)

theorem norm_col_mul_row (v : QCol ι) (w : QRow κ) : ‖v * w‖ = ‖v‖ * ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← tr_adj_mul_self, adj_mul, mul_assoc, ← mul_assoc v.adj, adj_mul_col, smul_mul, one_mul,
    mul_smul, tr_smul, tr_adj_mul_self, mul_pow]

@[simp]
theorem norm_mul_scalar (v : QCol ι) (q : ℍ) : ‖v * scalar q‖ = ‖v‖ * ‖q‖ := by
  rw [norm_col_mul_row, norm_scalar]

theorem norm_sq_eq_sum_row {A : QMat ι κ} {s} (h : A.Rows s)
    : ‖A‖ ^ 2 = ∑ i ∈ s, ‖unitRow i * A‖ ^ 2 := by
  obtain ⟨t, ht⟩ := A.exists_cols
  rw [norm_sq_eq_sum h ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_sq_eq_sum (rows_univ _) (ht.mul _)]
  simp only [unitRow_mul_apply, Fintype.sum_unique]

theorem norm_sq_eq_sum_col {A : QMat ι κ} {t} (h : A.Cols t)
    : ‖A‖ ^ 2 = ∑ j ∈ t, ‖A * unitCol j‖ ^ 2 := by
  simpa only [norm_adj, ← adj_unitCol, ← adj_mul] using norm_sq_eq_sum_row h.adj

theorem norm_mul_le (A : QMat ι κ) (B : QMat κ γ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  obtain ⟨s, ha, hb⟩ := (A.eventually_cols.and B.eventually_rows).exists
  -- Expand the product into outer products along the common axis.
  have hprod : A * B = ∑ j ∈ s, (A * unitCol j) * (unitRow j * B) := by
    calc
      _ = A * diagId s * B := by rw [ha.mul_diagId]
      _ = _ := by
        rw [diagId_eq_sum, mul_sum, sum_mul]
        simp only [mul_assoc]
  rw [hprod]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_col_mul_row]
  have h := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun j => ‖A * unitCol j‖) (fun j => ‖unitRow j * B‖)
  rwa [← norm_sq_eq_sum_col ha, ← norm_sq_eq_sum_row hb,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

instance : NonUnitalNormedRing (QMat ι ι) where
  dist_eq := SeminormedAddGroup.dist_eq
  norm_mul_le := norm_mul_le

instance [Finite ι] : NormedRing (QMat ι ι) where
  dist_eq := SeminormedAddGroup.dist_eq
  norm_mul_le := norm_mul_le

instance [Finite ι] : NormedAlgebra ℝ (QMat ι ι) where
  norm_smul_le := norm_smul_le

instance : NormedStarGroup (QMat ι ι) where
  norm_star_le A := (norm_adj A).le

end Norm

section Continuity

/-- Matrix multiplication is a bounded bilinear map. -/
def mulL : QMat ι κ →L[ℝ] QMat κ γ →L[ℝ] QMat ι γ :=
  mulLinear.mkContinuous₂ 1 fun A B => by rw [_root_.one_mul]; exact norm_mul_le A B

/-- Entry as continuous linear map. -/
def entryL (i : ι) (j : κ) : QMat ι κ →L[ℝ] ℍ :=
  (entry i j).mkContinuous 1 fun A => by rw [_root_.one_mul]; exact norm_entry_le A i j

/-- Trace on a finite-dimensional block. -/
def trL [Finite ι] : QMat ι ι →L[ℝ] ℝ := trLinear.mkContinuous _ abs_tr_le

/-- Adjoint as linear isometry. -/
def adjₗᵢ : QMat ι κ ≃ₗᵢ[ℝ] QMat κ ι := ⟨adjLinearEquiv, norm_adj⟩

/-- Scalars as a linear isometry onto one-by-one matrices. -/
def scalarₗᵢ : ℍ ≃ₗᵢ[ℝ] QMat Unit Unit where
  toFun := scalar
  invFun A := A () ()
  left_inv _ := rfl
  right_inv := scalar_entry_self
  map_add' := scalar_add
  map_smul' := scalar_smul
  norm_map' := norm_scalar

@[simp]
theorem scalarₗᵢ_apply (q : ℍ) : scalarₗᵢ q = scalar q := rfl

theorem continuous_mul : Continuous (fun p : QMat ι κ × QMat κ γ => p.1 * p.2) := mulL.continuous₂

@[fun_prop]
theorem continuous_entry (i : ι) (j : κ) : Continuous (fun A : QMat ι κ => A i j) :=
  (entryL i j).continuous

@[fun_prop]
theorem continuous_adj : Continuous (fun A : QMat ι κ => A.adj) := adjₗᵢ.continuous

@[fun_prop]
theorem continuous_tr [Finite ι] : Continuous (fun A : QMat ι ι => A.tr) := trL.continuous

@[fun_prop]
theorem continuous_scalar : Continuous scalar := scalarₗᵢ.continuous

open scoped Topology

section
variable {X : Type*} {l : Filter X}

theorem _root_.Filter.Tendsto.qmat_entry
    {f : X → QMat ι κ} {f₀ : QMat ι κ} (hf : Filter.Tendsto f l (𝓝 f₀)) (i : ι) (j : κ)
    : Filter.Tendsto (fun x => f x i j) l (𝓝 (f₀ i j)) :=
  ((continuous_entry i j).continuousAt.tendsto.comp hf :)

theorem _root_.Filter.Tendsto.qmat_adj
    {f : X → QMat ι κ} {f₀ : QMat ι κ} (hf : Filter.Tendsto f l (𝓝 f₀))
    : Filter.Tendsto (fun x => (f x).adj) l (𝓝 ((f₀).adj)) :=
  (continuous_adj.continuousAt.tendsto.comp hf :)

theorem _root_.Filter.Tendsto.qmat_mul
    {f : X → QMat ι κ} {f₀ : QMat ι κ} {g : X → QMat κ γ} {g₀ : QMat κ γ}
    (hf : Filter.Tendsto f l (𝓝 f₀)) (hg : Filter.Tendsto g l (𝓝 g₀))
    : Filter.Tendsto (fun x => f x * g x) l (𝓝 (f₀ * g₀)) :=
  (continuous_mul.continuousAt.tendsto.comp (hf.prodMk_nhds hg) :)

end

section
variable {X : Type*} [TopologicalSpace X]

@[fun_prop]
theorem _root_.Continuous.qmat_mul
    {f : X → QMat ι κ} {g : X → QMat κ γ} (hf : Continuous f) (hg : Continuous g)
    : Continuous (fun x => f x * g x) :=
  (continuous_mul.comp (hf.prodMk hg) :)

end

section
variable {X : Type*} [TopologicalSpace X] {x₀ : X}

@[fun_prop]
theorem _root_.ContinuousAt.qmat_mul
    {f : X → QMat ι κ} {g : X → QMat κ γ} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    : ContinuousAt (fun x => f x * g x) x₀ :=
  (continuous_mul.continuousAt.comp (hf.prodMk hg) :)

end

@[fun_prop]
theorem continuous_single (i : ι) (j : κ) : Continuous (single i j) := by
  simp_rw [show single i j = _ from funext (single_eq i j)]
  fun_prop

theorem isClosed_rows (s : Finset ι) : IsClosed {A : QMat ι κ | A.Rows s} := by
  simp_rw [← diagId_mul_eq_self]
  exact isClosed_eq (continuous_const.qmat_mul continuous_id) continuous_id

theorem isClosed_cols (t : Finset κ) : IsClosed {A : QMat ι κ | A.Cols t} := by
  simp_rw [← mul_diagId_eq_self]
  exact isClosed_eq (continuous_id.qmat_mul continuous_const) continuous_id

theorem isClosed_on (s : Finset ι) : IsClosed {A : QMat ι ι | A.On s} :=
  (isClosed_rows s).inter (isClosed_cols s)

end Continuity

section Finite

variable [Finite ι] [Finite κ]

instance : ProperSpace (QMat ι κ) := FiniteDimensional.proper ℝ _

end Finite

section Supported

/-- Finite-dimensional coordinate subspace. -/
def supported (s : Finset ι) (t : Finset κ) : Submodule ℝ (QMat ι κ) where
  carrier := {A | A.Rows s ∧ A.Cols t}
  zero_mem' := ⟨rows_zero _, cols_zero _⟩
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  smul_mem' _ _ h := ⟨h.1.smul _, h.2.smul _⟩

@[simp]
theorem mem_supported {A : QMat ι κ} {s t} : A ∈ supported s t ↔ A.Rows s ∧ A.Cols t := Iff.rfl

instance (s : Finset ι) (t : Finset κ) : FiniteDimensional ℝ (supported s t) := by
  -- Restriction to the rectangle detects every nonzero entry.
  let restrict : supported s t →ₗ[ℝ] (↑s × ↑t → ℍ) :=
    LinearMap.pi fun p => (entry p.1.val p.2.val).comp (supported s t).subtype
  apply FiniteDimensional.of_injective restrict
  rw [injective_iff_map_eq_zero]
  intro A h
  apply Subtype.ext
  refine QMat.ext fun i j => ?_
  by_contra hij
  obtain ⟨hr, hc⟩ := mem_supported.mp A.property
  exact hij (congrFun h (⟨i, hr hij⟩, ⟨j, hc hij⟩))

end Supported

end OAI.NumberTheory.BSD.RADCOM.QMat
