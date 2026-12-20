/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Tint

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
  -- Use the upper triangle for real coordinates and the lower for imaginary ones.
  -- The adjoint supplies the other half, so halve the diagonal.
  let u (i j : ℕ) : ℍ :=
    if color i = color j then (if i ≤ j then 1 else if color i = .M then qi else 0) else 0
  let w (i j : ℕ) := QMat.scalar (u i j) * QMat.unitRow j
  let a (i j : ℕ) : D :=
    if i = j then (2 : ℝ)⁻¹ • cr i j else if i < j then cr i j else ci i j
  let v (i j : ℕ) (t : Bool) :=
    if t then QMat.unitRow i + w i j else QMat.unitRow i - w i j
  let c (i j : ℕ) (t : Bool) : D := (if t then (2 : ℝ)⁻¹ else -2⁻¹) • a i j
  -- Discard missing directions and the zero row from the negative diagonal sign.
  let S := Finset.univ.filter fun p : ↥s × ↥s × Bool =>
    u p.1 p.2.1 ≠ 0 ∧ v p.1 p.2.1 p.2.2 ≠ 0
  refine ⟨↥S, inferInstance, fun ⟨(i,j,t),_⟩ => v i j t,
    fun ⟨(i,j,t),_⟩ => c i j t, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨i,j,t⟩,_⟩
    have hw : (w i j).Cols s := (QMat.cols_unitRow j.property).mul _
    cases t
    · exact (QMat.cols_unitRow i.property).sub hw
    · exact (QMat.cols_unitRow i.property).add hw
  · rintro ⟨⟨i,j,t⟩,hp⟩
    have h : color i = color j := by
      by_contra hn
      exact (Finset.mem_filter.mp hp).2.1 (by simp [u, hn])
    have hu : u i j ∈ (color i).coeff := by
      simp only [u, ite_eq_left h]
      split <;> cases color i <;> simp
    have hw : (w i j).Ray (color i) :=
      (QMat.Graded.scalar hu).mul (by rw [h]; exact QMat.Graded.unitRow _)
    have hi : (QMat.unitRow i.val).Ray (color i) := .unitRow _
    exact ⟨color i, by cases t; exact hi.sub hw; exact hi.add hw⟩
  · rintro x hx ⟨⟨i,j,t⟩,_⟩
    obtain ⟨⟨p,hp⟩, ⟨q,hq⟩, _⟩ := mem_qRatI_iff.mp (Color.coeff_le_qRatI _ (hx.mem i j))
    refine ⟨(if t then (2 : ℚ)⁻¹ else -2⁻¹) *
      (if i.val = j.val then 2⁻¹ * p else if i.val < j.val then p else q), ?_⟩
    change c i j t x = _
    unfold c a
    split_ifs <;> simp [hp, hq] <;> rfl
  · intro x
    let A (i j : ℕ) := a i j x • QMat.single i j (u i j)
    -- Polarize each direction, then recombine transposed pairs entrywise.
    have pair (i j : ℕ) :
        (∑ t, if u i j ≠ 0 ∧ v i j t ≠ 0 then c i j t x • (v i j t).sq else 0).mat =
          A i j + (A i j).adj := by
      by_cases h : u i j = 0
      · simp [A, h, QMat.single_eq]
      have drop (t) : (if u i j ≠ 0 ∧ v i j t ≠ 0 then c i j t x • (v i j t).sq else 0) =
          c i j t x • (v i j t).sq := by
        by_cases e : v i j t = 0 <;> simp [h, e]
      rw [mat_sum, Fintype.sum_bool, drop, drop, mat_smul, mat_smul]
      simp only [v, c, A, Bool.false_eq_true, ↓reduceIte, smul_apply, smul_eq_mul, mat_sq,
        QMat.adj_add, QMat.adj_sub, QMat.add_mul, QMat.sub_mul, QMat.mul_add, QMat.mul_sub,
        QMat.adj_smul, QMat.single_eq, QMat.adj_unitRow, QMat.adj_mul, w,
        QMat.mul_assoc, QMat.adj_unitCol]
      module
    have cell (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) :
        A i j + (A j i).adj = QMat.single i j (tintProj s x i j) := by
      apply QMat.ext
      intro k l
      simp only [A, QMat.adj_smul, QMat.adj_single, QMat.add_apply, QMat.smul_apply,
        QMat.single_apply, tintProj_entry]
      split
      · by_cases h : color i = color j
        · rw [ite_eq_left ⟨hi,hj,h⟩]
          simp only [u, ite_eq_left h, ite_eq_left h.symm]
          have er (m n) : cr m n x = (x m n).re := rfl
          have ei (m n) : ci m n x = (x m n).imI := rfl
          rcases eq_or_ne i j with rfl|hne
          · have hd : (x i i).imI = 0 := by rw [← x.coe_diagonal i]; rfl
            cases color i <;> simp [a, er, hd, Color.tint] <;>
              rw [← add_smul, ← add_mul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_mul,
                ← Quaternion.coe_mul_eq_smul, mul_one]
          · rw [← h]
            rcases hne.lt_or_gt with lt|lt <;> cases color i <;>
              simp [a, hne, hne.symm, lt, lt.le, lt.not_ge, lt.not_gt, er, ei,
                ← x.star_apply i j, Color.tint, ← Quaternion.coe_mul_eq_smul, add_comm]
        · simp [u, h, Ne.symm h]
      · simp
    apply mat_injective
    let F (p : ↥s × ↥s × Bool) := c p.1 p.2.1 p.2.2 x • (v p.1 p.2.1 p.2.2).sq
    change _ = (∑ p : ↥S, F p.val).mat
    rw [Finset.univ_eq_attach, Finset.sum_attach, Finset.sum_filter]
    simp only [F, Fintype.sum_prod_type, mat_sum (γ := ↥s), pair, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j : ↥s => (A i j).adj)]
    simp only [← Finset.sum_add_distrib, cell _ _ (Subtype.property _) (Subtype.property _)]
    simpa only [Finset.univ_eq_attach, ← Finset.sum_attach s] using
      (QMat.sum_single (on_tintProj s x).1 (on_tintProj s x).2).symm

end OAI.NumberTheory.BSD.RADCOM.HMat
