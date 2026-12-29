/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Geo
public import OAI.NumberTheory.BSD.RADCOM.HMat.Positive
import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock

/-!
# Legal covariances

Openness and upward closure; preservation under restricting both anchors and pins.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter Topology

variable {I I' : Type} [Finite I] [Finite I']

/-- Swap PD blocks. -/
lemma pd_swap {A : HMat I} {M : QMat I I'} {B : HMat I'}
    (h : (A.block M B).PosDef) : (B.block M.adj A).PosDef := by
  have := h.select (Equiv.sumComm I' I).injective
  rwa [show (A.block M B).select (Equiv.sumComm I' I) = B.block M.adj A by hblock] at this

/-- PD criterion in both directions, packaged as equivalence. -/
lemma pd_dual (A : HMat I) (M : QMat I I') (B : HMat I') :
    A.PosDef ∧ (B - A⁻¹.pull M).PosDef ↔
      B.PosDef ∧ (A - B⁻¹.pull M.adj).PosDef := by
  change (A.PosDef ∧ (A.schur M B).PosDef) ↔
      (B.PosDef ∧ (B.schur M.adj A).PosDef)
  rw [← HMat.posDef_block_iff, ← HMat.posDef_block_iff]
  exact ⟨pd_swap, fun h => by simpa using pd_swap h⟩

namespace Pins

variable {P : Pins I} {X Y : HMat I}

theorem Legal.mono (h : P.Legal X) (hXY : X ≤ Y) : P.Legal Y :=
  legal_iff.mpr ⟨h.base_pos, h.margin.of_le (sub_le_sub_right hXY _)⟩

theorem Legal.floor_le (h : P.Legal X) : P.floor ≤ X :=
  sub_nonneg.mp h.margin.nonneg

theorem Legal.pos (h : P.Legal X) : X.PosDef :=
  h.base_pos.inv.of_le h.floor_le

theorem Legal.eventually (h : P.Legal X) : ∀ᶠ Y in 𝓝 X, P.Legal Y := by
  filter_upwards [(tendsto_id.sub tendsto_const_nhds).eventually h.margin.eventually]
    with Y hY using legal_iff.mpr ⟨h.base_pos, hY⟩

theorem isOpen_legal (P : Pins I) : IsOpen { X | P.Legal X } :=
  isOpen_iff_mem_nhds.mpr fun _ h => Legal.eventually h

@[simp] lemma base_empty : (empty I).base = 1 := by
  unfold base empty
  change 1 - (0 : QMat I Empty).cov = 1
  apply HMat.ext; simp only [qmat_simp]

private lemma inv_one (ι : Type) [Finite ι] : (1 : HMat ι)⁻¹ = 1 :=
  HMat.ext (QMat.inv_eq_of_mul_eq_one (QMat.one_mul _))

private lemma select_one (f : I ↪ I') : (1 : HMat I').select f = 1 := by
  apply HMat.ext
  simp only [qmat_simp, QMat.select_mul_adj f.injective]

variable (R : Pins I)

/-- Positivity after removing a precision contribution. -/
lemma precision_sub_iff {A : HMat I} :
    (A - R.mat.cov).PosDef ↔ A.PosDef ∧ (R.res A⁻¹).PosDef := by
  rw [res, pd_dual, and_iff_right HMat.posDef_one, inv_one, HMat.pull_adj, HMat.one_push]

lemma after_eq (h : X.PosDef) (hR : (R.res X).PosDef) :
    R.after X = X + (R.res X)⁻¹.push (X.mat * R.mat) := by
  have hS : IsUnit (1 + (-1 : ℝ) • X⁻¹⁻¹.pull R.mat).mat := by
    simpa only [h.inv_inv, neg_one_smul, ← sub_eq_add_neg, res] using hR.isUnit
  simpa only [after, res, h.inv_inv, neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add] using
    HMat.inv_add_cov_smul X⁻¹ R.mat (-1) h.inv.isUnit hS

variable (f : I ↪ I')

omit [Finite I'] in
lemma pull_map (X' : HMat I') :
    X'.pull (R.map f).mat = (X'.select f).pull R.mat := by
  change X'.pull ((QMat.select f).adj * R.mat) = _
  rw [HMat.pull_mul, HMat.pull_adj]
  rfl

omit [Finite I'] in
lemma res_map (X' : HMat I') : (R.map f).res X' = R.res (X'.select f) := by
  rw [res, res, R.pull_map]

-- The residual at the identity lives on the pins, so adding empty anchors
-- preserves it. The floor is the corresponding update of the identity.
private lemma base_pos_iff_res (P : Pins I) : P.base.PosDef ↔ (P.res 1).PosDef := by
  rw [base, precision_sub_iff, inv_one, and_iff_right HMat.posDef_one]

private lemma floor_eq (P : Pins I) (h : P.base.PosDef) :
    P.floor = 1 + (P.res 1)⁻¹.push P.mat := by
  simpa only [after, inv_one, HMat.mat_one, QMat.one_mul, floor, base] using
    P.after_eq HMat.posDef_one ((base_pos_iff_res P).mp h)

omit [Finite I'] in
private lemma select_pull (A : HMat I) (f : I ↪ I') :
    (A.pull (QMat.select f)).select f = A := by
  change (A.pull _).push (QMat.select f) = A
  rw [← HMat.pull_adj, ← HMat.pull_mul, QMat.select_mul_adj f.injective, HMat.pull_one]

lemma base_map_select (P : Pins I) (f : I ↪ I') :
    (P.map f).base.select f = P.base := by
  change (1 - ((QMat.select f).adj * P.mat).cov).select f = 1 - P.mat.cov
  rw [HMat.sub_select, select_one, QMat.cov_mul, HMat.push_adj, select_pull]

lemma base_map_pos (P : Pins I) (f : I ↪ I') (h : P.base.PosDef) : (P.map f).base.PosDef := by
  rwa [base_pos_iff_res, res_map, select_one, ← base_pos_iff_res]

lemma floor_map_formula (P : Pins I) (f : I ↪ I') (h : P.base.PosDef) :
    (P.map f).floor = 1 + (P.floor - 1).pull (QMat.select f) := by
  rw [floor_eq _ (P.base_map_pos f h), floor_eq _ h, res_map, select_one, add_sub_cancel_left]
  change 1 + (P.res 1)⁻¹.push ((QMat.select f).adj * P.mat) = _
  rw [HMat.push_mul, HMat.push_adj]

lemma floor_map_select (P : Pins I) (f : I ↪ I') (h : P.base.PosDef) :
    (P.map f).floor.select f = P.floor := by
  rw [floor_map_formula P f h, HMat.add_select, select_one, select_pull, add_sub_cancel]

end Pins

variable {P : Pins I} {P' : Pins I'} {X' : HMat I'}

namespace PinEmb

variable (e : PinEmb P P')

lemma base_le_map : P'.base ≤ (P.map e.anc).base := by
  rw [← sub_nonneg]
  let F := QMat.select e.pin
  suffices (P.map e.anc).base - P'.base = (P'.mat * (1 - F.adj * F)).cov by
    rw [this]
    exact QMat.cov_nonneg _
  change (1 - ((QMat.select e.anc).adj * P.mat).cov) - (1 - P'.mat.cov) = _
  rw [← e.compat]
  unfold F
  apply HMat.ext
  simp only [qmat_simp, QMat.mul_assoc, QMat.mul_assoc_of_eq (QMat.select_mul_adj e.pin.injective)]
  abel

include e
lemma base_pos (h : P'.base.PosDef) : P.base.PosDef := by
  rw [← P.base_map_select e.anc]
  exact (h.of_le e.base_le_map).select e.anc.injective

lemma floor_le (h : P'.base.PosDef) : P.floor ≤ P'.floor.select e.anc := by
  rw [← P.floor_map_select e.anc (e.base_pos h)]
  exact HMat.select_mono _ (h.inv_anti e.base_le_map)

end PinEmb

theorem Pins.Legal.select (h : P'.Legal X') (e : PinEmb P P') :
    P.Legal (X'.select e.anc) := by
  rw [legal_iff]
  refine ⟨e.base_pos h.base_pos, (h.margin.select e.anc.injective).of_le ?_⟩
  rw [HMat.sub_select]
  exact sub_le_sub_left (e.floor_le h.base_pos) _

end OAI.NumberTheory.BSD.RADCOM.C10
