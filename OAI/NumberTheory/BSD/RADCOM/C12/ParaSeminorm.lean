/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Para
import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymPos
import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ParaSym

/-! # Representing lattice quadratic functions by seminorms -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Para

open OAI.NumberTheory.BSD.RADCOM.Energy
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem exists_seminorm {f : (ι → ℤ) → ℝ} (h : Para f) (hf : ∀ x, 0 ≤ f x)
    : ∃ p : Seminorm ℝ (ι → ℝ), ∀ x, f x = p (fun i => x i) ^ 2 := by
  obtain ⟨A, r⟩ := h.represent
  have hA : 0 ≤ A := SymMat.nonneg_of_ev_int (fun x => (r x) ▸ hf x)
  obtain ⟨M, hM⟩ := SymMat.exists_gram hA
  let L := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap.comp M.mulVecLin
  refine ⟨(normSeminorm ℝ (EuclideanSpace ℝ ι)).comp L, fun x => ?_⟩
  let v : ι → ℝ := fun i => x i
  change f x = ‖L v‖ ^ 2
  rw [r, SymMat.ev_eq, hM, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]
  rfl

theorem exists_seminorm_prod {f : (ι → ℤ) × (κ → ℤ) → ℝ} (h : Para f) (hf : ∀ x, 0 ≤ f x)
    : ∃ p : Seminorm ℝ ((ι → ℝ) × (κ → ℝ)), ∀ x y,
      f (x, y) = p ((fun i => x i), (fun i => y i)) ^ 2 := by
  let e := LinearEquiv.sumArrowLequivProdArrow ι κ ℤ ℤ
  let e' := LinearEquiv.sumArrowLequivProdArrow ι κ ℝ ℝ
  obtain ⟨p, hp⟩ := (h.comp e.toLinearMap.toAddMonoidHom).exists_seminorm (fun _ => hf _)
  refine ⟨p.comp e'.symm.toLinearMap, fun x y => ?_⟩
  change f (x, y) = p (e'.symm _) ^ 2
  have z := hp (Sum.elim x y)
  have w
      : e' (fun i => ((Sum.elim x y i : ℤ) : ℝ)) = ((fun i => (x i : ℝ)), (fun i => (y i : ℝ))) :=
    rfl
  rw [← w, e'.symm_apply_apply]
  exact z

end OAI.NumberTheory.BSD.RADCOM.C11.Para
