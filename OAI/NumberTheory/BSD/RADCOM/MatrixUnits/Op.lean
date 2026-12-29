/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.MatrixUnits
public import Mathlib.Data.Matrix.Basis

/-!
# The matrix-ring action

`MatrixUnits.act` extends the action of matrix units to square matrices with entries
in a commuting algebra.
-/

@[expose] public section

open Matrix

namespace OAI.NumberTheory.BSD.RADCOM.MatrixUnits

variable (I R : Type*) [Fintype I] [Semiring R]

@[simps]
def std [DecidableEq I] : MatrixUnits I (Matrix I I R) where
  e i j := Matrix.single i j 1
  mul_same i j k := by rw [single_mul_single_same, one_mul]
  mul_ne _ _ _ _ h := single_mul_single_of_ne _ _ _ _ h _
  sum := sum_single_one

variable {I R}
variable (m : MatrixUnits I R)

/-- The basic additive operation. -/
def op : Matrix I I R →+ R where
  toFun A := ∑ i, ∑ j, A i j * m.e i j
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma op_apply (A : Matrix I I R) : m.op A = ∑ i, ∑ j, A i j * m.e i j := rfl

/-- If the entries of `A` commute with `e i j`, left multiplication by this unit
selects row `j` of `A` and places it in row `i`. -/
lemma e_mul_op (A : Matrix I I R) (i j : I) (hc : ∀ k l, Commute (m.e i j) (A k l)) :
    m.e i j * m.op A = ∑ k, A j k * m.e i k := by
  simp only [op_apply, Finset.mul_sum, fun k l => (hc k l).left_comm]
  rw [Fintype.sum_eq_single j]
  · simp only [m.mul_same]
  · intro k h
    simp [fun l => m.mul_ne i j k l h.symm]

lemma op_mul (A B : Matrix I I R) (hc : ∀ i j k l, Commute (m.e i j) (B k l)) :
    m.op (A * B) = m.op A * m.op B := by
  rw [m.op_apply (A * B), m.op_apply A, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- Row i contributes (A i ᵥ* B) ⬝ᵥ m.e i. Row selection gives A i ⬝ᵥ (B *ᵥ m.e i).
  simp only [Finset.sum_mul, mul_assoc, fun j => m.e_mul_op B i j (hc i j)]
  exact dotProduct_assoc (A i) (m.e i) B

variable [DecidableEq I]

lemma op_diagonal (f : I → R) :
    m.op (diagonal f) = ∑ i, f i * m.e i i := by
  rw [op_apply]
  exact Finset.sum_congr rfl fun i _ => diagonal_dotProduct f (m.e i) i

@[simp]
lemma op_scalar (x : R) :
    m.op (scalar I x) = x := by
  rw [scalar_apply, op_diagonal, ← Finset.mul_sum, m.sum, mul_one]

@[simp]
lemma op_one : m.op 1 = 1 := by simpa only [map_one] using m.op_scalar 1

variable {k S : Type*} [CommSemiring k] [Semiring S] [Algebra k R] [Algebra k S]
variable (B : S →ₐ[k] R)

def act (hc : ∀ i j s, Commute (m.e i j) (B s)) : Matrix I I S →ₐ[k] R where
  toFun A := m.op (B.mapMatrix A)
  __ := m.op.comp B.mapMatrix.toAddMonoidHom
  map_one' := by rw [map_one, m.op_one]
  map_mul' A C := by
    rw [map_mul]
    exact m.op_mul _ _ (fun _ _ _ _ => hc ..)
  commutes' x := by
    rw [AlgHom.commutes]
    exact m.op_scalar (algebraMap k R x)

variable (hc : ∀ i j s, Commute (m.e i j) (B s))

lemma act_apply (A : Matrix I I S) :
    m.act B hc A = ∑ i, ∑ j, B (A i j) * m.e i j := rfl

lemma act_diagonal (f : I → S) :
    m.act B hc (diagonal f) = ∑ i, B (f i) * m.e i i := by
  change m.op ((diagonal f).map B) = _
  rw [diagonal_map (map_zero B), m.op_diagonal]

lemma e_mul_act (A : Matrix I I S) (i j : I) :
    m.e i j * m.act B hc A = ∑ k, B (A j k) * m.e i k :=
  m.e_mul_op (A.map B) i j (fun _ _ => hc i j _)

end OAI.NumberTheory.BSD.RADCOM.MatrixUnits
