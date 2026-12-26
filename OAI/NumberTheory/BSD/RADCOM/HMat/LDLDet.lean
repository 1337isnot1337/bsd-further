/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
public import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Positive definiteness from LDL pivots. Monotonicity and Cauchy-Schwarz style bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

namespace HMat

variable {ι κ : Type} {A B : HMat ι}

theorem diag_pull [Fintype ι] (d : ι → ℝ) (X : QMat ι κ)
    : (diag d).pull X = ∑ i, d i • (QMat.unitRow i * X).sq := by
  rw [diag_eq_sum, sum_pull]
  simp only [smul_pull, ← QMat.sq_adj, QMat.adj_unitCol, QMat.sq_mul]

section LDL

variable [LinearOrder ι]

variable [Fintype ι]

theorem pull_ldlMat_univ (h : 0 ≤ A)
    : (diag (A.ldlD Finset.univ)).pull (A.ldlMat Finset.univ) = A := by
  rw [diag_pull]
  refine Eq.trans ?_ (sum_ldl h (on_univ A))
  exact Finset.sum_congr rfl fun i hi => by rw [ldlMat, QMat.unitRow_mul_stackRows _ hi]

theorem gdet_ldlMat (h : 0 ≤ A) : (A.ldlMat Finset.univ).gdet = 1 := by
  rw [QMat.gdet_triangular id]
  · simp [ldlMat_apply]
  · intro i j hij hj
    rw [ldlMat_apply, ite_eq_left (Finset.mem_univ i)]
    exact ldlRow_of_lt h (on_univ A) (Finset.mem_univ i) (lt_of_le_of_ne hj (Ne.symm hij))

/-- `A` is congruent to its diagonal of pivots by a unit triangular, hence invertible, matrix. -/
theorem posDef_iff_ldl (h : 0 ≤ A) : A.PosDef ↔ ∀ i, 0 < A.ldlD Finset.univ i := by
  have hx : (A.ldlMat Finset.univ).IsFullCol :=
    QMat.isUnit_iff_isFullCol.mp (QMat.gdet_pos.mp (by rw [gdet_ldlMat h]; exact one_pos))
  have e := posDef_pull_iff_of_card (A := diag (A.ldlD Finset.univ))
    (X := A.ldlMat Finset.univ) rfl
  rwa [pull_ldlMat_univ h, posDef_diag, and_iff_left hx] at e

end LDL

theorem EntriesIn.exists_eq_pull_diag
    {S : Type} [SetLike S ℍ] [SubfieldClass S ℍ] [StarMemClass S ℍ]
    {R : S} [Finite ι]
    (ha : A.EntriesIn R) (h : 0 ≤ A)
    : ∃ (d : ι → ℝ) (X : QMat ι ι),
      (∀ i, (d i : ℍ) ∈ R) ∧ (∀ i, 0 ≤ d i) ∧ (A.PosDef ↔ ∀ i, 0 < d i) ∧ X.EntriesIn R ∧ X.gdet = 1
        ∧ A = (diag d).pull X := by
  let := Fintype.ofFinite ι
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨
    _,
    _,
    ha.ldlD _,
    ldlD_nonneg h _,
    posDef_iff_ldl h,
    ha.ldlMat _,
    gdet_ldlMat h,
    (pull_ldlMat_univ h).symm
  ⟩

theorem detP_add_cov [Finite ι] (ha : A.PosDef) (x : QCol ι)
    : (A + x.cov).detP = A.detP * (1 + A⁻¹.quad x) := by
  have := detP_update ha x 1
  rw [one_smul, one_mul, max_eq_left (add_nonneg zero_le_one (quad_nonneg ha.inv.nonneg _))] at this
  exact this

theorem detP_mono [Finite ι] : Monotone (detP (ι := ι)) := by
  intro A B h
  by_cases ha : A.PosDef
  · rw [show B = A + (B - A) by abel]
    refine nonneg_cov_induction
      (fun X => A.detP ≤ (A + X).detP)
      (by simp)
      (fun X hx ih x => ih.trans ?_)
      (sub_nonneg.mpr h)
    have hp := ha.of_le (le_add_of_nonneg_right hx)
    rw [← add_assoc, detP_add_cov hp]
    exact le_mul_of_one_le_right (detP_nonneg _)
      (le_add_of_nonneg_right (quad_nonneg hp.inv.nonneg _))
  rw [detP_of_not_posDef ha]
  exact detP_nonneg _

end HMat
end OAI.NumberTheory.BSD.RADCOM
