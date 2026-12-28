/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
public import Mathlib.Data.Matrix.Basic

/-! Scalar matrices on columns. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical

namespace Ob
open Arr
variable {K : Type*} [Field K] [C.Linear K] {τ : Type*} (X Y : C.Ob)

section
variable [Finite ι] [Finite κ]

theorem pr_mtrx_inc (M : Matrix ι κ K) (i j) :
    (X.colsStack ι).pr i ⊚ X.mtrx M ⊚ (X.colsStack κ).inc j = X.sca (M i j) :=
  X.pr_opMat_inc (M.map (algebraMap K X.End)) i j

theorem mtrx_inc (M : Matrix ι κ K) (j) :
    X.mtrx M ⊚ (X.colsStack κ).inc j = X.col (fun i => M i j) :=
  X.opMat_inc (M.map (algebraMap K X.End)) j

theorem mtrx_zero : X.mtrx (0 : Matrix ι κ K) = (X.cols κ).zero (X.cols ι) := by
  simp only [mtrx, Matrix.zero_apply, sca_zero]
  exact Stack.mat_zero ..

variable {f : C.Arr}

theorem mtrx_natural (M : Matrix ι κ K) (h : f :ₒ X ⟶ Y) :
    Y.mtrx M ⊚ f.cols κ = f.cols ι ⊚ X.mtrx M := by
  rw [Arr.cols_eq κ h, Arr.cols_eq ι h]
  unfold mtrx colsMap
  rw [Stack.mat_diag, Stack.diag_mat]
  · simp only [sca_comp _ h.tgt, comp_sca _ h.src]
  all_goals exact fun _ => h

theorem mtrx_diagonal [DecidableEq ι] (d : ι → K) :
    X.mtrx (Matrix.diagonal d) = (X.colsStack ι).diag (X.colsStack ι) (fun i => X.sca (d i)) := by
  change X.opMat ((Matrix.diagonal d).map (algebraMap K X.End)) = _
  rw [Matrix.diagonal_map (map_zero _)]
  exact X.opMat_diagonal _

theorem mtrx_one [DecidableEq ι] : X.mtrx (1 : Matrix ι ι K) = (X.cols ι).id := by
  change X.opMat ((1 : Matrix ι ι K).map (algebraMap K X.End)) = _
  rw [Matrix.map_one _ (map_zero _) (map_one _), opMat_one]

end

open scoped Matrix

section
variable [Fintype κ] [Finite ι] [Finite τ]

theorem mtrx_mul (M : Matrix ι κ K) (N : Matrix κ τ K) :
    X.mtrx (M * N) = X.mtrx M ⊚ X.mtrx N := by
  change X.opMat ((M * N).map (algebraMap K X.End)) = _
  rw [Matrix.map_mul]
  exact X.opMat_mul _ _

theorem mono_mtrx [DecidableEq ι] (M : Matrix κ ι K) (N : Matrix ι κ K) (h : N * M = 1) :
    (X.mtrx M).Mono := by
  apply mono_of_left_inv (g := X.mtrx N)
  rw [← mtrx_mul, h, mtrx_one, src_mtrx]

theorem epi_mtrx [DecidableEq ι] (M : Matrix ι κ K) (N : Matrix κ ι K) (h : M * N = 1) :
    (X.mtrx M).Epi := by
  apply epi_of_right_inv (g := X.mtrx N)
  rw [← mtrx_mul, h, mtrx_one, tgt_mtrx]

@[wt] theorem iso_mtrx_unit [DecidableEq κ] (M : (Matrix κ κ K)ˣ) :
    (X.mtrx (M : Matrix κ κ K)).Iso :=
  ⟨X.mono_mtrx _ _ M.inv_val, X.epi_mtrx _ _ M.val_inv⟩

theorem iso_mtrx [DecidableEq κ] {M : Matrix κ κ K} (h : IsUnit M) : (X.mtrx M).Iso := by
  obtain ⟨M,rfl⟩ := h
  exact X.iso_mtrx_unit M

end
end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
