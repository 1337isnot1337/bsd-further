/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.BSD.RADCOM.HMat.HBlock
public import OAI.NumberTheory.BSD.RADCOM.Region.InverseProof

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
open scoped Quaternion

variable {ι κ η : Type} {I J C D W Z : HMat ι}

/-! ## Direct sums of regions (not necessarily orthogonal) -/

theorem row_sum (hi : 0 ≤ I) (hj : 0 ≤ J) {A B : QMat κ ι}
    (ha : A.RowLE I.mat) (hb : B.RowLE J.mat) :
    (A + B).RowLE (I + J).mat :=
  (ha.trans (rowLE_add_left hi hj)).add (hb.trans (rowLE_add_right hi hj))

theorem relDelta_sum (hi : 0 ≤ I) (hj : 0 ≤ J)
    (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat) :
    (I + J).relDelta (W + Z) = I.relDelta W * J.relDelta Z := by
  obtain ⟨X, hx, hx', -⟩ := getFS hi hj d
  obtain ⟨Y, hy, hy', -⟩ := getFS hj hi d.symm
  rw [relDelta_frame (add_nonneg hi hj) (show (W + Z).mat.RowLE _ from row_sum hi hj hw hz)
      (sum_frame hi hj d hx hy hx' hy'),
    relDelta_frame hi hw hx, relDelta_frame hj hz hy, pull_split hx' hy',
    pull_split (hz.mul_eq_zero hx') (hw.mul_eq_zero hy'), detP_block_diag, detP_block_diag,
    div_mul_div_comm]

theorem capacity_sum {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat) :
    (I + J).capacity (C + D) (W + Z) = I.capacity C W * J.capacity D Z := by
  refine tendsto_nhds_unique (tendsto_capacity (h.add_add k) _) ?_
  apply ((tendsto_capacity h W).mul (tendsto_capacity k Z)).congr
  intro t
  rw [smul_add, add_add_add_comm W Z,
    relDelta_sum h.ref_nonneg k.ref_nonneg d (supp_pad h hw t) (supp_pad k hz t),
    rank_add_eq.mpr (disjoint_mono d h.rowLE k.rowLE), pow_add, div_mul_div_comm]

theorem factor_split (h : I.IsCost C) (k : J.IsCost D)
    (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    [Finite κ] [Finite η] {X : QMat ι κ} {Y : QMat ι η}
    (hx : J.mat * X = 0) (hy : I.mat * Y = 0) :
    factor (I + J) (C + D) (X.hcat Y) = factor I C X * factor J D Y := by
  unfold factor
  rw [capacity_sum h k d (.refl _) (.refl _), pull_split hx hy, detP_block_diag, div_mul_div_comm]

/-! ## Cross term -/

theorem adj_row {B : QMat ι κ} (hc : B.ColLE I.mat) : B.adj.RowLE I.mat := by
  simpa only [adj_mat] using hc.adj

theorem row_cross (hi : 0 ≤ I) (hj : 0 ≤ J)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat) :
    (W + Z + (2 : ℝ) • B.herm).mat.RowLE (I + J).mat := by
  have he : ((2 : ℝ) • B.herm).mat = B.adj + B := by
    simp only [qmat_simp, smul_smul]; norm_num; abel
  rw [mat_add, he]
  exact (row_sum hi hj hw hz).add (row_sum hi hj (adj_row hc) hr)

theorem pull_cross (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat)
    {X : QMat ι κ} {Y : QMat ι η} (hx : J.mat * X = 0) (hy : I.mat * Y = 0) :
    (W + Z + (2 : ℝ) • B.herm).pull (X.hcat Y) =
      (W.pull X).block (X.adj * B * Y) (Z.pull Y) := by
  rw [add_pull, pull_split (hz.mul_eq_zero hx) (hw.mul_eq_zero hy)]
  have h1 := hr.mul_eq_zero hx
  have h2 := (adj_row hc).mul_eq_zero hy
  have h1' : X.adj * B.adj = 0 := by simpa [qmat_simp] using congrArg QMat.adj h1
  have h2' : Y.adj * B = 0 := by simpa [qmat_simp] using congrArg QMat.adj h2
  hblock
  simp only [qmat_simp, QMat.mul_assoc, h1, QMat.mul_assoc_of_eq h1', h2,
    QMat.mul_assoc_of_eq h2', mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)]

theorem row_sub_corr (hz : Z.mat.RowLE J.mat) {B : QMat ι ι} (hr : B.RowLE J.mat)
    (V : HMat ι) : (Z - V.pull B).mat.RowLE J.mat :=
  hz.sub ((V.pull_rowLE B).trans hr)

theorem schur_frame (h : I.IsCost C) (hw : W.mat.RowLE I.mat)
    (hp : 0 < I.capacity C W) (Z : HMat ι)
    {B : QMat ι ι} (hc : B.ColLE I.mat)
    [Finite κ] {X : QMat ι κ} (hx : I.IsTFrame C X) (Y : QMat ι η) :
    (W.pull X).schur (X.adj * B * Y) (Z.pull Y) = (Z - (I.tinv C W).pull B).pull Y := by
  rw [schur, sub_pull, pull_tinv_tframe h hw hp hx hc, pull_mul]

theorem capacity_schur {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat) :
    (I + J).capacity (C + D) (W + Z + (2 : ℝ) • B.herm) =
      I.capacity C W * J.capacity D (Z - (I.tinv C W).pull B) := by
  obtain ⟨X, hx, hx', -⟩ := getTS h k.ref_nonneg d
  obtain ⟨Y, hy, hy', -⟩ := getTS k h.ref_nonneg d.symm
  rw [formula (h.add_add k) (row_cross h.ref_nonneg k.ref_nonneg hw hz hc hr)
      (sum_tframe h k d hx hy hx' hy'),
    formula h hw hx, formula k (row_sub_corr hz hr _) hy,
    factor_split h k d hx' hy', pull_cross hw hz hc hr hx' hy', detP_block, mul_mul_mul_comm]
  by_cases hp : (W.pull X).PosDef
  · rw [schur_frame h hw ((pos_iff h hw hx).mpr hp) Z hc hx]
  · rw [detP_of_not_posDef hp, mul_zero, zero_mul, zero_mul]

/-! ## Orthogonal sums of regions -/

/-- Pushing a block-diagonal matrix along two frames side by side pushes each block separately. -/
theorem push_block_diag (A : HMat κ) (G : HMat η) (R : QMat ι κ) (S : QMat ι η) :
    (A.block 0 G).push (R.hcat S) = A.push R + G.push S := by
  hblock

/-- For orthogonal regions, tangent frames supported in each region make the compressed matrix
block diagonal, so its inverse is taken block by block. -/
theorem tinv_sum_orthogonal {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
    (k : J.IsCost D) (d : I.mat * J.mat = 0)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
    (hp : 0 < I.capacity C W) (hq : 0 < J.capacity D Z) :
    (I + J).tinv (C + D) (W + Z) = I.tinv C W + J.tinv D Z := by
  have d' : J.mat * I.mat = 0 := by simpa using congrArg QMat.adj d
  -- The row projector of `I` fixes `I` and is killed by `J`, so the row spaces are disjoint.
  have hI : I.mat.rowProj.ColLE I.mat := by
    rw [rowProj_eq_colProj]
    exact QMat.colLE_colProj.mp (.refl _)
  have hd := QMat.disjoint_rowSpace_iff_split.mpr ⟨_, QMat.mul_rowProj _, hI.mul_eq_zero d'⟩
  -- Each frame is supported in its own region, so the other region annihilates it.
  obtain ⟨R, hR, hRI⟩ := getT h
  obtain ⟨S, hS, hSJ⟩ := getT k
  have hJR : J.mat * R = 0 := hRI.mul_eq_zero d'
  have hIS : I.mat * S = 0 := hSJ.mul_eq_zero d
  -- Together the two frames form a supported tangent frame for the sum.
  have hRS := sum_tframe h k hd hR hS hJR hIS
  have hsupp : (R.hcat S).ColLE (I + J).mat := QMat.hcat_colLE.mpr
    ⟨hRI.trans (rowLE_iff_colLE.mp (rowLE_add_left h.ref_nonneg k.ref_nonneg)),
      hSJ.trans (rowLE_iff_colLE.mp (rowLE_add_right h.ref_nonneg k.ref_nonneg))⟩
  have hpos : 0 < (I + J).capacity (C + D) (W + Z) := by
    rw [capacity_sum h k hd hw hz]
    exact mul_pos hp hq
  have hA : IsUnit (W.pull R).mat := ((pos_iff' h hR hRI).mp hp).isUnit
  have hG : IsUnit (Z.pull S).mat := ((pos_iff' k hS hSJ).mp hq).isUnit
  -- With no cross term, the block inverse has no Schur correction.
  have hinv : ((W.pull R).block 0 (Z.pull S))⁻¹ = (W.pull R)⁻¹.block 0 (Z.pull S)⁻¹ := by
    rw [inv_block hA (by rwa [schur_zero])]
    simp [correction]
  rw [tinv_tframe (h.add_add k) hpos hRS hsupp,
    pull_split (hz.mul_eq_zero hJR) (hw.mul_eq_zero hIS), hinv, push_block_diag,
    ← tinv_tframe h hp hR hRI, ← tinv_tframe k hq hS hSJ]

end OAI.NumberTheory.BSD.RADCOM.HMat.RegionProof
