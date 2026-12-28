/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Complex
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
import OAI.NumberTheory.BSD.RADCOM.QMat.Coords
import Mathlib.Algebra.Ring.Periodic

/-!
# Elementary moves on integral width matrices

Matrix ingredients for Euler characteristic induction:

* The determinant changes by the smaller determinant on incrementing
  one diagonal entry.
* We can reach the zero matrix by diagonal steps and integral involutions:
  shift a diagonal to 1, shear to isolate it, then shift it to 0.
-/

open scoped Quaternion Matrix

namespace OAI.NumberTheory.BSD.RADCOM.RRAux

open QMat

variable {ι : Type}

section Det

open Matrix

private theorem det_row
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (j : ι) (h : ∀ i, i ≠ j → M j i = 0)
    : M.det = M j j * (M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val).det := by
  rw [M.twoBlockTriangular_det' (· = j) (by rintro _ rfl; exact h)]
  congr 1
  convert Matrix.det_unique (M.toSquareBlockProp (· = j))
  rfl

private theorem det_step
    [Fintype ι] [DecidableEq ι]
    (j : ι) (M N : Matrix ι ι ℂ) (h : ∀ i k, N i k = M i k + if i = j ∧ k = j then 1 else 0)
    : N.det = M.det + (N.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val).det := by
  have L : N = M.updateRow j (M j + (1 : Matrix ι ι ℂ) j) := by
    ext i k
    by_cases hi : i = j
    · subst i; simp [h, Matrix.one_apply, eq_comm]
    · simp [h, hi]
  conv_lhs => rw [L, det_updateRow_add, updateRow_eq_self]
  congr 1
  rw [det_row _ j (fun i hi => by rw [updateRow_self, Matrix.one_apply_ne (Ne.symm hi)]),
    updateRow_self, Matrix.one_apply_eq, _root_.one_mul]
  congr 1
  ext i k
  rw [submatrix_apply, submatrix_apply, updateRow_ne i.prop, h]
  simp [i.prop]

private theorem row_sq_apply [DecidableEq ι] (j i k : ι)
    : (unitRow j).sq i k = if i = j ∧ k = j then 1 else 0 := by
  rw [HMat.mat_sq, adj_unitRow, unitCol_mul_unitRow, QMat.single_apply]

public theorem complexDet_step [Finite ι] (W : HMat ι) (j : ι)
    : (W + (unitRow j).sq).complexDet
      = W.complexDet
        + ((W + (unitRow j).sq).select (Subtype.val : {i // i ≠ j} → ι)).complexDet := by
  classical
  let := Fintype.ofFinite ι
  have hsel (V : HMat ι)
      : (V.select (Subtype.val : {i // i ≠ j} → ι)).mat.complex
        = V.mat.complex.submatrix Subtype.val Subtype.val := by
    apply Matrix.ext
    intro i k
    simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, HMat.complexDet_eq, HMat.complexDet_eq, HMat.complexDet_eq, hsel]
  refine det_step _ _ _ (fun i k => ?_)
  rw [HMat.mat_add, complex_add, Matrix.add_apply, complex_apply (unitRow j).sq.mat, row_sq_apply]
  split <;> rfl

end Det

section Integral

variable {g : Prop} {c : ι → Color}

private theorem re_int {d : Color} {x : ℍ} (h : x ∈ d.intCoeff g) : ∃ n : ℤ, (n : ℝ) = x.re := by
  have hy : x ∈ qIntI := by
    cases d with
    | E => exact qInt_le _ h
    | M =>
      by_cases hg : g
      · rwa [Color.intCoeff_M hg] at h
      · rw [Color.intCoeff_of_not hg] at h
        exact qInt_le _ h
  obtain ⟨n, m, rfl⟩ := mem_qIntI.mp hy
  exact ⟨n, by simp⟩

public theorem diagonal_int {W : HMat ι} (h : W.Integral g c) (j : ι)
    : ∃ n : ℤ, (n : ℝ) = W.diagonal j :=
  re_int (h.mem j j)

public theorem sq_integral (j : ι) : (unitRow j).sq.Integral g c := (Graded.unitRow _).sq

private theorem zsq_zero {j k : ι} (h : k ≠ j) (n : ℤ)
    : (n • (unitRow j).sq).mat * unitCol k = 0 := by
  classical
  rw [HMat.mat_int_smul, ← Int.cast_smul_eq_zsmul ℝ, QMat.smul_mul, HMat.mat_sq, QMat.mul_assoc,
    unitRow_mul_unitCol, ite_eq_right (Ne.symm h), QMat.mul_zero, smul_zero]

private theorem shift_pivot {W : HMat ι} (h : W.Integral g c) (j : ι)
    : ∃ n : ℤ, (W + n • (unitRow j).sq) j j = 1 := by
  classical
  obtain ⟨n, hn⟩ := diagonal_int h j
  refine ⟨1 - n, ?_⟩
  rw [HMat.mat_add, HMat.mat_int_smul, add_apply, zsmul_apply, row_sq_apply, ← W.coe_diagonal, ← hn]
  have hn' : ((n : ℝ) : ℍ) = (n : ℍ) := map_intCast (algebraMap ℝ ℍ) n
  simp [hn', add_sub_cancel]

variable [Finite ι]

/-- At a unit pivot the involution subtracts the square of the pivot row
and restores the unit diagonal entry. -/
private theorem isolate {W : HMat ι} (h : W.Integral g c) (j : ι) (hj : W j j = 1)
    : ∃ B : QMat ι ι, B.Integral g c c ∧ B * B = 1 ∧
      W.pull B - (unitRow j).sq = W - (unitRow j * W.mat).sq := by
  classical
  let r := unitRow j * W.mat
  have hp : r * unitCol j = 1 := by
    rw [show r = unitRow j * W.mat from rfl, ← scalar_entry, hj, scalar_one]
  let B := 1 - unitCol j * (unitRow j + r)
  have hB : B.Integral g c c :=
    Graded.one.sub ((Graded.unitCol j).mul ((Graded.unitRow j).add ((Graded.unitRow j).mul h.mat)))
  have hb : B * unitCol j = - unitCol j := by
    dsimp only [B]
    rw [QMat.sub_mul, QMat.one_mul, QMat.mul_assoc, QMat.add_mul, hp, unitRow_mul_unitCol_self,
      QMat.mul_add, QMat.mul_one]
    abel
  refine ⟨B, hB, ?_, HMat.ext ?_⟩
  · change B * (1 - unitCol j * (unitRow j + r)) = 1
    rw [QMat.mul_sub, QMat.mul_one, ← QMat.mul_assoc, hb, QMat.neg_mul]
    dsimp only [B]
    abel
  · have hr : r * B = - unitRow j := by
      dsimp only [B]
      rw [QMat.mul_sub, QMat.mul_one, ← QMat.mul_assoc, hp, QMat.one_mul]
      abel
    have he : B.adj * W.mat = W.mat - (unitRow j + r).adj * r := by
      dsimp only [B]
      rw [adj_sub, adj_one, adj_mul, adj_unitCol, QMat.sub_mul, QMat.one_mul, QMat.mul_assoc]
    have hc : W.mat * unitCol j = r.adj := by
      dsimp only [r]
      rw [adj_mul, adj_unitRow, W.adj_mat]
    rw [HMat.mat_sub, HMat.mat_sub, HMat.mat_pull, he, QMat.sub_mul, QMat.mul_assoc, hr,
      QMat.mul_neg, adj_add, QMat.add_mul, HMat.mat_sq, HMat.mat_sq]
    change W.mat * (1 - unitCol j * (unitRow j + r)) - _ - _ = W.mat - r.adj * r
    rw [QMat.mul_sub, QMat.mul_one, ← QMat.mul_assoc, hc, QMat.mul_add]
    abel

/-- Diagonal steps and involutions suffice for induction on integral width matrices. -/
public theorem integral_induction
    (P : HMat ι → Prop)
    (zero : P 0) (step : ∀ W : HMat ι, W.Integral g c → ∀ j : ι, P W ↔ P (W + (unitRow j).sq))
    (move : ∀ W : HMat ι,
      W.Integral g c → ∀ B : QMat ι ι, B.Integral g c c → B * B = 1 → P (W.pull B) → P W)
    (W : HMat ι) (hW : W.Integral g c)
    : P W := by
  classical
  let := Fintype.ofFinite ι
  have steps (V : HMat ι) (h : V.Integral g c) (j : ι) (n : ℤ)
      : P V ↔ P (V + n • (unitRow j).sq) := by
    have per : Function.Periodic (fun m : ℤ => P (V + m • (unitRow j).sq)) 1 := by
      intro m
      simpa only [add_smul, one_smul, ← add_assoc] using
        propext (step _ (h.add ((sq_integral j).zsmul m)) j).symm
    simpa using (iff_of_eq (per.int_mul_eq n)).symm
  suffices ∀ s : Finset ι, ∀ V : HMat ι,
      V.Integral g c → (∀ k ∉ s, V.mat * unitCol k = 0) → P V from
    this Finset.univ W hW (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro V _ hz
    have : V = 0 :=
      HMat.ext <| ext_col fun k => by rw [hz k (by simp), HMat.mat_zero, QMat.zero_mul]
    rwa [this]
  | @insert j s _ ih =>
    intro V h hz
    obtain ⟨n, hp⟩ := shift_pivot h j
    apply (steps V h j n).mpr
    let X := V + n • (unitRow j).sq
    have hx : X.Integral g c := h.add ((sq_integral j).zsmul _)
    obtain ⟨B, hB, hbb, corr⟩ := isolate hx j hp
    apply move X hx B hB hbb
    have hy := (hx.pull hB).sub (sq_integral j)
    rw [← sub_add_cancel (X.pull B) (unitRow j).sq, ← step _ hy]
    apply ih _ hy
    intro k hk
    rw [corr, HMat.mat_sub, QMat.sub_mul, HMat.mat_sq, QMat.mul_assoc]
    by_cases he : k = j
    · subst k
      rw [← scalar_entry, hp, scalar_one, QMat.mul_one, adj_mul, X.adj_mat, adj_unitRow, sub_self]
    · have hz' : X.mat * unitCol k = 0 := by
        dsimp only [X]
        rw [HMat.mat_add, QMat.add_mul, hz k (by simp [he, hk]), zsq_zero he, add_zero]
      rw [QMat.mul_assoc, hz', QMat.mul_zero, QMat.mul_zero, sub_zero]

public theorem complexDet_move (W : HMat ι) {B : QMat ι ι} (h : B.Integral g c c) (hbb : B * B = 1)
    : (W.pull B).complexDet = W.complexDet := by
  have hc : B.EntriesIn qComplex := h.coeff.tint.entriesIn Color.tintCoeff_le_qComplex
  have hv : B.vol = 1 := by
    rw [vol_complex hc, pow_two, ← norm_mul, ← complexDet_mul_of_left hc, hbb, complexDet_one,
      norm_one]
  rw [HMat.complexDet_pull _ hc, hv, _root_.mul_one]

public theorem complexDet_zero [Nonempty ι] : (0 : HMat ι).complexDet = 0 := by
  classical
  let := Fintype.ofFinite ι
  apply Complex.ofReal_injective
  rw [HMat.complexDet_eq, HMat.mat_zero, complex_zero, Matrix.det_zero, Complex.ofReal_zero]

public theorem complexDet_empty [IsEmpty ι] (W : HMat ι) : W.complexDet = 1 := by
  have : W = 1 := HMat.ext_apply fun i => isEmptyElim i
  rw [this, HMat.complexDet_one]

end Integral

end OAI.NumberTheory.BSD.RADCOM.RRAux
