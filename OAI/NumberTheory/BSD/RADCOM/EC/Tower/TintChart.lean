/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Tint
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross

/-!
# Linear chart by ray squares

Express the orthogonal tint projection as a finite sum of squares of
allowed rows, with continuous linear coefficients rational on allowed widths.
-/

noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.HMat

local notation "V" => HMat ℕ
local notation "D" => HMat ℕ →L[ℝ] ℝ

private def cr (i j : ℕ) : D where
  toFun x := (x i j).re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Quaternion.continuous_re.comp ((QMat.continuous_entry i j).comp continuous_mat)

private def ci (i j : ℕ) : D where
  toFun x := (x i j).imI
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Quaternion.continuous_imI.comp ((QMat.continuous_entry i j).comp continuous_mat)

/-- Fixed finite expansion of the tint projection by allowed squares,
with continuous linear coefficients rational on allowed widths. -/
public lemma exists_chart (s : Finset ℕ) :
    ∃ (J : Type) (_ : Fintype J) (v : J → QRow ℕ) (c : J → HMat ℕ →L[ℝ] ℝ),
      (∀ j, (v j).Cols s) ∧ (∀ j, ∃ k, (v j).Ray k) ∧
      (∀ (x : HMat ℕ), x.Allowed → ∀ j, ∃ r : ℚ, c j x = (r : ℝ)) ∧
      ∀ x, tintProj s x = ∑ j, c j x • (v j).sq := by
  classical
  -- Use every ordered pair. The two signs cancel the diagonal terms,
  -- and the adjoint supplies a second copy of the whole projection.
  let u (i j : ℕ) (b : Bool) : ℍ :=
    if color i = color j then (if b then 1 else if color i = .M then qi else 0) else 0
  let w (i j : ℕ) (b : Bool) := QMat.scalar (u i j b) * QMat.unitRow j
  let a (i j : ℕ) (b : Bool) := if b then cr i j else ci i j
  let v (i j : ℕ) (b t : Bool) :=
    if t then QMat.unitRow i + w i j b else QMat.unitRow i - w i j b
  let c (i j : ℕ) (b t : Bool) := (if t then (1/4 : ℝ) else -(1/4)) • a i j b
  refine ⟨↥s × ↥s × Bool × Bool, inferInstance,
    fun ⟨i,j,b,t⟩ => v i j b t, fun ⟨i,j,b,t⟩ => c i j b t, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,j,b,t⟩
    have h : (w i j b).Cols s := (QMat.cols_unitRow j.property).mul _
    cases t
    · exact (QMat.cols_unitRow i.property).sub h
    · exact (QMat.cols_unitRow i.property).add h
  · rintro ⟨i,j,b,t⟩
    have hw : (w i j b).Ray (color i) := by
      by_cases h : color i = color j
      · have hu : u i j b ∈ (color i).coeff := by
          simp only [u, ite_eq_left h]
          cases color i <;> cases b <;> simp
        exact (QMat.Graded.scalar hu).mul (by rw [h]; exact QMat.Graded.unitRow _)
      · simp only [w, u, ite_eq_right h, QMat.scalar_zero, QMat.zero_mul]
        exact QMat.Graded.zero
    refine ⟨color i, ?_⟩
    cases t
    · exact (QMat.Graded.unitRow _).sub hw
    · exact (QMat.Graded.unitRow _).add hw
  · rintro x hx ⟨i,j,b,t⟩
    obtain ⟨⟨p,hp⟩, ⟨q,hq⟩, _⟩ := mem_qRatI_iff.mp (Color.coeff_le_qRatI _ (hx.mem i j))
    have hr : ∃ r : ℚ, a i j b x = (r : ℝ) := by
      cases b
      · exact ⟨q, hq.symm⟩
      · exact ⟨p, hp.symm⟩
    obtain ⟨r,hr⟩ := hr
    refine ⟨(if t then 1/4 else -(1/4)) * r, ?_⟩
    cases t <;> simp [c, hr]
  · intro x
    let A (i j : ℕ) (b : Bool) := a i j b x • ((QMat.unitRow i).adj * w i j b)
    have entry (i j : ↥s) : A i j true + A i j false = QMat.single i.val j.val (tintProj s x i j) := by
      have e (b : Bool) : (QMat.unitRow i.val).adj * w i j b = QMat.single i.val j.val (u i j b) := by
        rw [QMat.single_eq, QMat.adj_unitRow, QMat.mul_assoc]
      apply QMat.ext
      intro k l
      simp only [A, a, Bool.false_eq_true, ↓reduceIte, e, QMat.add_apply, QMat.smul_apply, QMat.single_apply,
        tintProj_entry, i.property, j.property, true_and]
      split
      · change (x i j).re • u i j true + (x i j).imI • u i j false = _
        by_cases h : color i = color j
        · simp only [u, ite_eq_left h]
          cases color i <;> simp [Color.tint, ← Quaternion.coe_mul_eq_smul]
        · simp [u, h]
      · simp
    have H : ∑ i : ↥s, ∑ j : ↥s, (A i j true + A i j false) = (tintProj s x).mat := by
      simpa only [entry, Finset.univ_eq_attach, ← Finset.sum_attach s] using
        QMat.sum_single (on_tintProj s x).1 (on_tintProj s x).2
    apply mat_injective
    calc
      _ = (1/2 : ℝ) • ((tintProj s x).mat + (tintProj s x).mat.adj) := by rw [adj_mat]; module
      _ = _ := by
        rw [← H]
        simp only [Fintype.sum_prod_type, mat_sum, QMat.adj_sum,
          ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Fintype.sum_bool, c, v, Bool.false_eq_true, ↓reduceIte, QMat.sq_add,
          QMat.sq_sub, smul_apply, smul_eq_mul, mat_smul, mat_add,
          mat_sub, mat_cross, A, QMat.adj_add, QMat.adj_smul, QMat.adj_mul, QMat.adj_adj]
        module

end OAI.NumberTheory.BSD.RADCOM.HMat
