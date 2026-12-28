/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.SPD.Metric

/-!
# Some bounds for matrices and vector norms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Grid
open Matrix WithLp

universe u v w

open scoped Matrix.Norms.Frobenius
variable {n m : Type*} [Fintype n] [Fintype m]

def vnorm (x : n → ℝ) := √(x ⬝ᵥ x)

theorem vnorm_nonneg (x : n → ℝ) : 0 ≤ vnorm x := Real.sqrt_nonneg _

theorem vnorm_sq (x : n → ℝ) : vnorm x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem vnorm_eq_norm (x : n → ℝ) : vnorm x = ‖toLp 2 x‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp [vnorm, dotProduct, ← sq]

theorem abs_dot_le (x y : n → ℝ) : |x ⬝ᵥ y| ≤ vnorm x * vnorm y := by
  rw [vnorm_eq_norm, vnorm_eq_norm, mul_comm]
  simpa [EuclideanSpace.inner_toLp_toLp] using abs_real_inner_le_norm (toLp 2 y) (toLp 2 x)

theorem dot_le (x y : n → ℝ) : x ⬝ᵥ y ≤ vnorm x * vnorm y :=
  le_of_abs_le (abs_dot_le x y)

theorem vnorm_frob (x : n → ℝ) : vnorm x = ‖replicateCol Unit x‖ := by
  rw [frobenius_norm_replicateCol, vnorm_eq_norm]

theorem vnorm_mulVec (A : Matrix m n ℝ) (x : n → ℝ) : vnorm (A *ᵥ x) ≤ ‖A‖ * vnorm x := by
  rw [vnorm_frob, vnorm_frob, replicateCol_mulVec]
  exact frobenius_norm_mul ..

theorem vnorm_neg (x : n → ℝ) : vnorm (-x) = vnorm x := by simp [vnorm]

theorem vnorm_add (x y : n → ℝ) : vnorm (x + y) ≤ vnorm x + vnorm y := by
  simp only [vnorm_eq_norm]
  exact norm_add_le (toLp 2 x) (toLp 2 y)

theorem vnorm_smul (a : ℝ) (x : n → ℝ) : vnorm (a • x) = |a| * vnorm x := by
  simp only [vnorm_eq_norm]
  exact norm_smul a (toLp 2 x)

theorem vnorm_single [DecidableEq n] (i : n) (a : ℝ) : vnorm (Pi.single i a) = |a| := by
  simp [vnorm, ← sq, Real.sqrt_sq_eq_abs]

theorem entry_le_vnorm (x : n → ℝ) (i : n) : |x i| ≤ vnorm x := by
  rw [vnorm_eq_norm]
  exact PiLp.norm_apply_le (toLp 2 x) i

/-- The Frobenius norm is the Euclidean norm of the vector of row norms. -/
theorem frob_eq_vnorm_rows (A : Matrix m n ℝ) :
    ‖A‖ = vnorm (fun i => vnorm (A i)) := by
  change ‖toLp 2 (fun i => toLp 2 (A i))‖ = _
  rw [PiLp.norm_eq_of_L2, vnorm_eq_norm, PiLp.norm_eq_of_L2]
  simp [vnorm_eq_norm]

theorem row_le_frob (A : Matrix m n ℝ) (i : m) : vnorm (A i) ≤ ‖A‖ := by
  rw [frob_eq_vnorm_rows]
  exact le_of_abs_le (entry_le_vnorm (fun j => vnorm (A j)) i)

theorem entry_le_frob (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ :=
  (entry_le_vnorm _ _).trans (row_le_frob ..)

theorem vnorm_bound (x : n → ℝ) (b : ℝ) (hb : 0 ≤ b) (h : ∀ i, |x i| ≤ b)
    : vnorm x ≤ √(Fintype.card n) * b := by
  rw [vnorm_eq_norm, PiLp.norm_eq_of_L2]
  calc
    _ ≤ √(∑ _ : n, b ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb]

theorem frob_bound (A : Matrix m n ℝ) (b : ℝ) (hb : 0 ≤ b) (h : ∀ i j, |A i j| ≤ b)
    : ‖A‖ ≤ √(Fintype.card m) * √(Fintype.card n) * b := by
  rw [frob_eq_vnorm_rows, mul_assoc]
  apply vnorm_bound _ _ (by positivity)
  intro i
  rw [abs_of_nonneg (vnorm_nonneg _)]
  exact vnorm_bound (A i) b hb (h i)

theorem frob_one [DecidableEq n] : ‖(1 : Matrix n n ℝ)‖ = √(Fintype.card n) := by
  rw [← diagonal_one, frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
  simp

end OAI.NumberTheory.RankCircuits.Grid
