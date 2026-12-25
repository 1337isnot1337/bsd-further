/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Para
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.IntProbe

/-!
Polar matrix on a finite list of arguments and its positivity.
Representation of a parallelogram function on integers as a `SymMat`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι : Type*}

namespace C11
open Energy

variable {G : Type*} [AddCommGroup G]

/-- Polar (Gram) matrix on a list. -/
def polarMat (p : G → ℝ) (x : ι → G) : SymMat ι where
  mat := Matrix.of fun i j => polar p (x i) (x j)
  isSymm := Matrix.ext fun _ _ => polar_comm _ _ _

lemma polarMat_mat (p : G → ℝ) (x : ι → G) (i j : ι) :
    (polarMat p x).mat i j = polar p (x i) (x j) := rfl

namespace Para

variable [Fintype ι] {p : G → ℝ}

lemma polarMat_ev (h : Para p) (x : ι → G) (u v : ι → ℤ) :
    (polarMat p x).ev (fun i => u i) (fun i => v i) =
      polar p (∑ i, u i • x i) (∑ i, v i • x i) := by
  rw [h.polar_sum_left]
  simp only [SymMat.ev_eq, Matrix.mulVec, dotProduct, polarMat_mat, Finset.mul_sum,
    h.polar_sum_right, h.polar_zsmul_left, h.polar_zsmul_right, zsmul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma polarMat_ev_self (h : Para p) (x : ι → G) (u : ι → ℤ) :
    (polarMat p x).ev (fun i => u i) (fun i => u i) =
      p (∑ i, u i • x i) := by
  rw [h.polarMat_ev, h.polar_self]

lemma polarMat_nonneg (h : Para p) (hp : ∀ x, 0 ≤ p x) (x : ι → G) :
    0 ≤ polarMat p x := by
  apply SymMat.nonneg_of_ev_int
  intro u
  rw [h.polarMat_ev_self]
  apply hp

lemma represent {f : (ι → ℤ) → ℝ} (h : Para f) :
    ∃ A : SymMat ι, ∀ x : ι → ℤ, f x = A.ev (fun i => x i) (fun i => x i) := by
  classical
  refine ⟨polarMat f (fun i => Pi.single i 1), fun x => ?_⟩
  rw [h.polarMat_ev_self]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end Para
end C11
end OAI.NumberTheory.BSD.RADCOM
