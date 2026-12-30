/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Desk
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Split
import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I I' : Type} [Finite I] [Finite I']

namespace Pins

variable {P : Pins I} {X Y : HMat I} (R : Pins I)

/-- Precision criterion. -/
lemma legal_iff_precision :
    P.Legal X ↔ X.PosDef ∧ (P.base - X⁻¹).PosDef := by
  rw [legal_iff, floor]
  simpa only [QMat.adj_one, HMat.pull_one] using pd_dual P.base (1 : QMat I I) X

lemma precision_sub_pos (h : X.PosDef) (hR : (R.res X).PosDef) :
    (X⁻¹ - R.mat.cov).PosDef :=
  R.precision_sub_iff.mpr ⟨h.inv, h.inv_inv.symm ▸ hR⟩

lemma precision_add_pos (h : Y.PosDef) : (Y⁻¹ + R.mat.cov).PosDef :=
  h.inv.of_le (le_add_of_nonneg_right (QMat.cov_nonneg _))

lemma after_pos (h : X.PosDef) (hR : (R.res X).PosDef) :
    (R.after X).PosDef :=
  (R.precision_sub_pos h hR).inv

lemma before_pos (h : Y.PosDef) : (R.before Y).PosDef :=
  (R.precision_add_pos h).inv

lemma precision_after (h : X.PosDef) (hR : (R.res X).PosDef) :
    (R.after X)⁻¹ = X⁻¹ - R.mat.cov :=
  (R.precision_sub_pos h hR).inv_inv

lemma precision_before (h : Y.PosDef) :
    (R.before Y)⁻¹ = Y⁻¹ + R.mat.cov :=
  (R.precision_add_pos h).inv_inv

lemma before_after (h : X.PosDef) (hR : (R.res X).PosDef) :
    R.before (R.after X) = X := by
  rw [before, R.precision_after h hR, sub_add_cancel, h.inv_inv]

lemma after_before (h : Y.PosDef) :
    R.after (R.before Y) = Y := by
  rw [after, R.precision_before h, add_sub_cancel_right, h.inv_inv]

lemma res_before_pos (h : Y.PosDef) : (R.res (R.before Y)).PosDef :=
  ((R.precision_sub_iff (A := Y⁻¹ + R.mat.cov)).mp (by
    rw [add_sub_cancel_right]; exact h.inv)).2

lemma before_eq (h : Y.PosDef) :
    R.before Y = Y - (1 + Y.pull R.mat)⁻¹.push (Y.mat * R.mat) := by
  have hR : (1 + Y.pull R.mat).PosDef :=
    HMat.posDef_one.of_le (le_add_of_nonneg_right (HMat.pull_nonneg h.nonneg _))
  have hS : IsUnit (1 + (1 : ℝ) • Y⁻¹⁻¹.pull R.mat).mat := by
    simpa only [h.inv_inv, one_smul] using hR.isUnit
  simpa only [before, h.inv_inv, one_smul] using
    HMat.inv_add_cov_smul Y⁻¹ R.mat 1 h.inv.isUnit hS

lemma res_before_eq (h : Y.PosDef) :
    R.res (R.before Y) = (1 + Y.pull R.mat)⁻¹ := by
  have hR : (1 + Y.pull R.mat).PosDef :=
    HMat.posDef_one.of_le (le_add_of_nonneg_right (HMat.pull_nonneg h.nonneg _))
  rw [res, R.before_eq h]
  let B := (Y.pull R.mat).mat
  let T := (1 + Y.pull R.mat)⁻¹.mat
  have left : B * T = 1 - T := eq_sub_of_add_eq' (by
    simpa only [B, T, qmat_simp, QMat.mul_assoc, add_comm] using hR.mul_inv)
  have right : T * B = 1 - T := eq_sub_of_add_eq' (by
    simpa only [B, T, qmat_simp, QMat.mul_assoc] using hR.inv_mul)
  have e : 1 - (B - B * (T * B)) = T := by
    rw [right, QMat.mul_sub, QMat.mul_one, sub_sub_cancel, left, sub_sub_cancel]
  exact HMat.ext (by simpa only [B, T, qmat_simp, QMat.mul_assoc] using e)

omit [Finite I] in
lemma res_le_one (h : 0 ≤ X) : R.res X ≤ 1 :=
  sub_le_self _ (HMat.pull_nonneg h _)

lemma before_mono (h : X.PosDef) (hxy : X ≤ Y) :
    R.before X ≤ R.before Y :=
  (R.precision_add_pos (h.of_le hxy)).inv_anti (by gcongr; exact h.inv_anti hxy)

section Map

variable (f : I ↪ I') {X' Y' : HMat I'}

lemma before_map (h : Y'.PosDef) :
    ((R.map f).before Y').select f = R.before (Y'.select f) := by
  rw [before_eq _ h, R.before_eq (h.select f.injective), R.pull_map]
  change (_ - (1 + (Y'.select f).pull R.mat)⁻¹.push
    (_ * ((QMat.select f).adj * R.mat))).select f = _
  apply HMat.ext; simp only [qmat_simp, QMat.mul_assoc]

lemma after_map (h : X'.PosDef) (hR : (R.res (X'.select f)).PosDef) :
    ((R.map f).after X').select f = R.after (X'.select f) := by
  have h' : ((R.map f).res X').PosDef := by rwa [R.res_map]
  rw [after_eq _ h h', R.after_eq (h.select f.injective) hR, R.res_map]
  change (_ + (R.res (X'.select f))⁻¹.push (_ * ((QMat.select f).adj * R.mat))).select f = _
  apply HMat.ext; simp only [qmat_simp, QMat.mul_assoc]

end Map

end Pins

namespace PinSplit

variable {P R Q : Pins I} (t : PinSplit P R Q) {X Y : HMat I}
include t

lemma base_eq : Q.base = P.base - R.mat.cov := by
  rw [Pins.base, Pins.base, t.cov, sub_add_eq_sub_sub]

lemma base_pos_iff :
    Q.base.PosDef ↔ P.base.PosDef ∧ (R.res P.floor).PosDef := by
  rw [t.base_eq]
  exact R.precision_sub_iff

lemma floor_after (h : P.base.PosDef) :
    Q.floor = R.after P.floor := by
  rw [Pins.after, Pins.floor, Pins.floor, h.inv_inv, t.base_eq]

lemma legal_after (h : P.Legal X) (hR : (R.res X).PosDef) :
    Q.Legal (R.after X) := by
  rw [Pins.legal_iff_precision]
  refine ⟨R.after_pos h.pos hR, ?_⟩
  rw [R.precision_after h.pos hR, t.base_eq, sub_sub_sub_cancel_right]
  exact (Pins.legal_iff_precision.mp h).2

lemma legal_before (h : Q.Legal Y) : P.Legal (R.before Y) := by
  rw [Pins.legal_iff_precision]
  refine ⟨R.before_pos h.pos, ?_⟩
  rw [R.precision_before h.pos, add_comm, sub_add_eq_sub_sub, ← t.base_eq]
  exact (Pins.legal_iff_precision.mp h).2

end PinSplit

end OAI.NumberTheory.BSD.RADCOM.C10
