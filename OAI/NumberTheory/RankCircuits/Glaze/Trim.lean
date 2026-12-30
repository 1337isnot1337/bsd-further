/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.RankCircuits.Glaze.Guard

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real Classical

variable {I J : Type*} {A B : Matrix I I ℝ} {u v : ℝ}

def pushZ (M : Matrix I J ℤ) : Matrix I J ℝ := M.map (Int.castRingHom ℝ)

def trim (d : ℕ) (A : Matrix I I ℝ) : Matrix I I ℤ := A.map (fun x => round (d * x))

lemma trim_int (d : ℕ) (M : Matrix I I ℤ) : trim d (pushZ M) = d • M := by
  ext i j
  rw [Matrix.smul_apply,nsmul_eq_mul]
  change round ((d:ℝ) * (M i j : ℝ)) = _
  rw [← Int.cast_natCast (R := ℝ), ←Int.cast_mul,round_intCast]

lemma trim_zero {d : ℕ} (h : ∀ i j, d * ‖A i j‖ < 1 / (2 : ℝ)) : trim d A = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  have g : |(d:ℝ) * A i j| < 1 / 2 := by
    rw [abs_mul, Nat.abs_cast]; exact h i j
  exact round_eq_zero_iff.mpr (Set.Ioo_subset_Ico_self (abs_lt.mp g))

namespace Guard
variable [Finite I]

lemma err (h : Guard u A) (d : ℕ) : Guard u (d • A - pushZ (trim d A)) := by
  apply h.of_support
  · intro i j hz
    simp [pushZ, trim, hz]
  intro i j
  rw [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul]
  exact (abs_sub_round ((d : ℝ) * A i j)).trans (by norm_num)

variable {d : ℕ}

lemma scaled (h : Guard u A) (p : 1 ≤ (d : ℝ)) : Guard (log d + u) (d • A) := by
  cases nonempty_fintype I
  rw [← one_mul A, ←Matrix.smul_mul]
  refine mul ?_ h
  rw [← Matrix.diagonal_one, ←Matrix.diagonal_smul]
  exact diagonal _ (log_nonneg p) (by simp [exp_log (by linarith : 0 < (d:ℝ))])

lemma snap (h : Guard u A) (p : 1 ≤ (d : ℝ)) :
    Guard (log d + u + 1) (pushZ (trim d A)) := by
  simpa [max_eq_left (by linarith [log_nonneg p] : u ≤ log d + u)] using
    (h.scaled p).sub (h.err d)

-- The three rounding errors sum in absolute value to at most 3/2.
-- Their signed sum is an integer, hence at most one in absolute value.
private lemma round_add_bound (x y : ℝ) :
    |round (x + y) - round x - round y| ≤ 1 := by
  have hx := abs_le.mp (abs_sub_round x)
  have hy := abs_le.mp (abs_sub_round y)
  have hxy := abs_le.mp (abs_sub_round (x + y))
  have lt : |((round (x + y) - round x - round y : ℤ) : ℝ)| < 2 := by
    push_cast
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact Int.le_of_lt_add_one (by exact_mod_cast lt)

/-- The addition defect vanishes off the support of either summand. -/
lemma err_add (h : Guard u A) (B : Matrix I I ℝ) (d : ℕ) :
    Guard u (pushZ (trim d (A+B) - trim d A - trim d B)) := by
  apply h.of_support
  · intro i j hz
    simp [pushZ, trim, hz]
  intro i j
  rw [Real.norm_eq_abs]
  change |((round (d * (A i j + B i j)) - round (d * A i j) - round (d * B i j) : ℤ) : ℝ)| ≤ 1
  rw [mul_add]
  exact_mod_cast round_add_bound (d * A i j) (d * B i j)

end Guard

lemma Guard.err_mul [Fintype I] (h : Guard u A) (g : Guard v B) {d : ℕ} (p : 1 ≤ (d : ℝ)) :
    Guard (log d + u + v + 3) (pushZ (trim d A * trim d B - d • trim d (A*B))) := by
  have k₁ := (h.err d).mul (g.snap p)
  have k₂ := (h.scaled p).mul (g.err d)
  have k₃ := ((h.mul g).err d).scaled p
  have k := k₃.sub (k₁.add k₂)
  convert k.mono (show _ ≤ log d + u + v + 3 by
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (le_sub_iff_add_le.mp (max_le (by linarith) (by linarith)))) using 1
  change (Int.castRingHom ℝ).mapMatrix _ = _
  rw [map_sub,map_mul,map_nsmul,smul_sub, sub_mul, mul_sub, Matrix.smul_mul _ A (d • _),
    Matrix.mul_smul]
  simp only [pushZ,RingHom.mapMatrix_apply]
  abel

lemma pushZ_mulVec [Fintype J] (M : Matrix I J ℤ) (x : J → ℤ) :
    (pushZ M).mulVec (fun j => (x j : ℝ)) = fun i => (M.mulVec x i : ℝ) := by
  ext; simp [pushZ,Matrix.mulVec,dotProduct]

lemma Guard.box [Fintype J] {M : Matrix I J ℤ} (h : Guard u (pushZ M))
    (x : J → ℤ) (b : ∀ j, |(x j : ℝ)| ≤ exp v) (i : I) :
    |(M.mulVec x i : ℝ)| ≤ exp (v + u) := by
  rw [← congrFun (pushZ_mulVec ..) i,exp_add, mul_comm]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.row i) (exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b j) (abs_nonneg _)

end OAI.NumberTheory.RankCircuits.Glaze
