/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Region.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Block
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis
public import OAI.NumberTheory.BSD.RADCOM.ST.QField
public import Mathlib.Analysis.Calculus.Deriv.Basic

public section

namespace OAI.NumberTheory.BSD.RADCOM.HMat
open Filter Topology
open scoped Quaternion

/-- Capacity calculus. -/
class RegionTheory : Prop where
  -- Tangent frames over the coefficient field.

  exists_tframe_in {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      {K : QField} (hiK : I.EntriesIn K) (hcK : C.EntriesIn K)
      {κ : Type} [Finite κ] (card : Nat.card κ = I.mat.rank - C.mat.rank) :
      ∃ Y : QMat ι κ, I.IsTFrame C Y ∧ Y.ColLE I.mat ∧ Y.EntriesIn K

  -- Testing tangent inequalities and strictness.

  tstrict_iff_quad {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) :
      I.TStrict C W ↔
        ∀ x : QCol ι, C.mat * x = 0 → 0 < I.quad x → 0 < W.quad x

  tstrict_iff_posDef {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
      I.TStrict C W ↔ (W.pull Y).PosDef

  eventually_le_padding {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
      (hle : C.TLe W Z) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ t : ℝ in atTop, W ≤ Z + ε • I + t • C

  -- Relative determinant.

  relDelta_nonneg {ι : Type} (I : HMat ι) (W : HMat ι) : 0 ≤ I.relDelta W

  relDelta_self {ι : Type} {I : HMat ι} (hi : 0 ≤ I) : I.relDelta I = 1

  relDelta_pos {ι : Type} {I W : HMat ι} (hi : 0 ≤ I) (hw : W.mat.RowLE I.mat) :
      0 < I.relDelta W ↔ I.Strict W

  -- Capacity and its evaluation.

  tendsto_capacity {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) :
      Tendsto (fun t : ℝ => I.relDelta (W + t • C) / t ^ C.mat.rank)
        atTop (𝓝 (I.capacity C W))

  capacity_zero_cost {ι : Type} (I : HMat ι) (W : HMat ι) :
      I.capacity 0 W = I.relDelta W

  capacity_tframe {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {κ : Type} [Finite κ] {Y : QMat ι κ} (hy : I.IsTFrame C Y) :
      I.capacity C W =
        I.capacity C I * (W.pull Y).detP / (I.pull Y).detP

  capacity_nonneg {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) : 0 ≤ I.capacity C W

  capacity_pos {ι : Type} {I C W : HMat ι} (h : I.IsCost C) (hw : W.mat.RowLE I.mat) :
      0 < I.capacity C W ↔ I.TStrict C W

  capacity_pos_of_tstrict {ι : Type} {I C W : HMat ι} (h : I.IsCost C) (hp : I.TStrict C W) :
      0 < I.capacity C W

  capacity_self_pos {ι : Type} {I C : HMat ι} (h : I.IsCost C) : 0 < I.capacity C I

  capacity_mono {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C) (hle : W ≤ Z) :
      I.capacity C W ≤ I.capacity C Z

  capacity_mono_tle {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C) (hle : C.TLe W Z) :
      I.capacity C W ≤ I.capacity C Z

  capacity_congr {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C) (he : C.TEq W Z) :
      I.capacity C W = I.capacity C Z

  capacity_smul {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) {s : ℝ} (hs : 0 ≤ s) :
      I.capacity C (s • W) =
        s ^ (I.mat.rank - C.mat.rank) * I.capacity C W

  capacity_change_ref {ι : Type} {I J C : HMat ι} (h : I.IsCost C)
      (hj : 0 ≤ J) (hs : I.mat.rowSpace = J.mat.rowSpace)
      (W : HMat ι) :
      I.capacity C W = I.relDelta J * J.capacity C W

  capacity_pull {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hw : W.mat.RowLE I.mat)
      {κ : Type} {X : QMat ι κ} (hx : (I.pull X).mat.rank = I.mat.rank) :
      (I.pull X).capacity (C.pull X) (W.pull X) = I.capacity C W

  -- Tangent inverse. Algebraic support, compression-congruence and
  -- entries properties are also available without positivity: see Tangent.

  tinv_nonneg {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) : 0 ≤ I.tinv C W

  tinv_mul {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) :
      (I.tinv C W).mat * W.mat * I.tproj C = I.tproj C

  tinv_mul_apply {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {κ : Type} {X : QMat ι κ} (hx : X.ColLE I.mat) (ht : C.mat * X = 0) :
      (I.tinv C W).mat * W.mat * X = X

  tinv_quad_pos {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {v : QRow ι} (hv : v.RowLE I.mat) :
      0 < (I.tinv C W).quad v.adj ↔ ¬v.RowLE C.mat

  tinv_resolvent {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) (hq : 0 < I.capacity C Z) :
      (I.tinv C W).mat - (I.tinv C Z).mat =
        (I.tinv C W).mat * (Z.mat - W.mat) * (I.tinv C Z).mat

  tinv_antitone {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) (hle : C.TLe W Z) :
      I.tinv C Z ≤ I.tinv C W

  -- Regularity in width.

  continuous_capacity {ι : Type} {I C : HMat ι} (h : I.IsCost C) : Continuous (I.capacity C)

  lipschitz_capacity {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      {s : Set (HMat ι)} (hs : Bornology.IsBounded s) :
      ∃ K, LipschitzOnWith K (I.capacity C) s

  capacity_growth {ι : Type} {I C : HMat ι} (h : I.IsCost C) :
      ∃ K : ℝ, 0 < K ∧ ∀ (W : HMat ι),
        I.capacity C W ≤ K * ‖W‖ ^ (I.mat.rank - C.mat.rank)

  continuousAt_tinv {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) :
      ContinuousAt (I.tinv C) W

  hasDerivAt_capacity {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      {f : ℝ → HMat ι} {t : ℝ}
      (hp : 0 < I.capacity C (f t)) (hd : HasDerivAt f W t) :
      HasDerivAt (fun x => I.capacity C (f x))
        (I.capacity C (f t) * ((I.tinv C (f t)).mat * W.mat).tr) t

  capacity_pos_add_ref {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) :
      ∀ᶠ t : ℝ in atTop, 0 < I.capacity C (W + t • I)

  exists_rat_padding {ι : Type} {I C : HMat ι} (h : I.IsCost C) (W : HMat ι) {ε : ℝ} (he : 0 < ε) :
      ∃ s : ℚ, 0 < s ∧ 0 < I.capacity C (W + s • I) ∧
        I.capacity C (W + s • I) < I.capacity C W + ε

  -- Disjoint regions (and Schur complement).

  capacity_sum {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat) :
      (I + J).capacity (C + D) (W + Z) = I.capacity C W * J.capacity D Z

  capacity_schur {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : Disjoint I.mat.rowSpace J.mat.rowSpace)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
      {B : QMat ι ι} (hc : B.ColLE I.mat) (hr : B.RowLE J.mat) :
      (I + J).capacity (C + D) (W + Z + (2 : ℝ) • B.herm) =
        I.capacity C W * J.capacity D (Z - (I.tinv C W).pull B)

  tinv_sum_orthogonal {ι : Type} {I J C D W Z : HMat ι} (h : I.IsCost C)
      (k : J.IsCost D) (d : I.mat * J.mat = 0)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE J.mat)
      (hp : 0 < I.capacity C W) (hq : 0 < J.capacity D Z) :
      (I + J).tinv (C + D) (W + Z) = I.tinv C W + J.tinv D Z

  -- Points and curves.

  capacity_point {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank = I.mat.rank) (W : HMat ι) :
      I.capacity C W = I.relDelta C

  tinv_point {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank = I.mat.rank) (W : HMat ι) :
      I.tinv C W = 0

  teq_point {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank = I.mat.rank)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat) :
      C.TEq W Z

  exists_curve_col {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank) :
      ∃ x : QCol ι, C.mat * x = 0 ∧ 0 < I.quad x ∧ x.ColLE I.mat

  capacity_curve {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      (hw : W.mat.RowLE I.mat)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
      I.capacity C W =
        I.capacity C I * max (W.quad x) 0 / I.quad x

  capacity_curve_supported {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank) (W : HMat ι)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) (hs : x.ColLE I.mat) :
      I.capacity C W =
        I.capacity C I * max (W.quad x) 0 / I.quad x

  pull_tinv_curve {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      (hw : W.mat.RowLE I.mat) (hp : 0 < I.capacity C W)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x)
      {κ : Type} {B : QMat ι κ} (hb : B.ColLE I.mat) :
      (I.tinv C W).pull B = (W.quad x)⁻¹ • (x.adj * B).sq

  tle_curve {ι : Type} {I C W Z : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat)
      {x : QCol ι} (hx : C.mat * x = 0) (hi : 0 < I.quad x) :
      C.TLe W Z ↔ W.quad x ≤ Z.quad x

  -- Adding a cost (freezing further tangent restrictions).

  capacity_add_smul_cost {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
      (k : I.IsCost D) (d : Disjoint C.mat.rowSpace D.mat.rowSpace)
      (W : HMat ι) {s : ℝ} (hs : 0 < s) :
      I.capacity (C + s • D) W = s ^ D.mat.rank * I.capacity (C + D) W

  capacity_critical {ι : Type} {I C D : HMat ι} (h : I.IsCost C)
      (k : I.IsCost D) (d : Disjoint C.mat.rowSpace D.mat.rowSpace) :
      I.capacity C D = I.relDelta (C + D)

  isCost_tcompress {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) :
      I.IsCost (I.tcompress C W)

  rank_tcompress {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W) :
      C.mat.rank + (I.tcompress C W).mat.rank = I.mat.rank

  -- Rank-one cost increment and width lines.

  capacity_ray_const {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι) {v : QRow ι} (hv : v.RowLE C.mat) (t : ℝ) :
      I.capacity C (W + t • v.sq) = I.capacity C W

  capacity_add_ray_cost {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
      I.capacity (C + s • v.sq) W = s * I.capacity (C + v.sq) W

  capacity_slope {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) :
      I.capacity (C + v.sq) W =
        I.capacity C W * (I.tinv C W).quad v.adj

  capacity_ray {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι) {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) :
      ∃ a : ℝ, ∀ t : ℝ, I.capacity C (W + t • v.sq) =
        I.capacity (C + v.sq) W * max (a + t) 0

  capacity_ray_of_pos {ι : Type} {I C W : HMat ι} (h : I.IsCost C)
      (hp : 0 < I.capacity C W)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) (t : ℝ) :
      I.capacity C (W + t • v.sq) =
        max (I.capacity C W + t * I.capacity (C + v.sq) W) 0

  capacity_ray_smul {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
      ∃ a : ℝ, ∀ t : ℝ, I.capacity C (W + t • (s • v.sq)) =
        I.capacity (C + s • v.sq) W * max (a + t) 0

  capacity_ray_cut {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (W : HMat ι)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
      I.capacity C (W - s • v.sq) =
        max (I.capacity C W - I.capacity (C + s • v.sq) W) 0

  capacity_curve_ray_cost {ι : Type} {I C : HMat ι} (h : I.IsCost C)
      (r : C.mat.rank + 1 = I.mat.rank)
      (W : HMat ι)
      {v : QRow ι} (hv : v.RowLE I.mat) (hn : ¬v.RowLE C.mat) {s : ℝ} (hs : 0 < s) :
      I.capacity (C + s • v.sq) W = I.capacity C (s • v.sq)

  -- Coordinate reference.

  relDelta_diagId {ι : Type} (s : Finset ι) (W : HMat ι) :
      (diagId s).relDelta W = (W.restr s).detP

  relDelta_one {ι : Type} [Finite ι] (W : HMat ι) : relDelta 1 W = W.detP

export RegionTheory (
  relDelta_nonneg relDelta_self relDelta_pos capacity_zero_cost relDelta_diagId relDelta_one)

namespace IsCost
export RegionTheory (
  exists_tframe_in tstrict_iff_quad tstrict_iff_posDef eventually_le_padding tendsto_capacity
  capacity_tframe capacity_nonneg capacity_pos capacity_pos_of_tstrict capacity_self_pos
  capacity_mono capacity_mono_tle capacity_congr capacity_smul capacity_change_ref capacity_pull
  tinv_nonneg tinv_mul tinv_mul_apply tinv_quad_pos tinv_resolvent tinv_antitone
  continuous_capacity lipschitz_capacity capacity_growth continuousAt_tinv hasDerivAt_capacity
  capacity_pos_add_ref exists_rat_padding capacity_sum capacity_schur tinv_sum_orthogonal
  capacity_point tinv_point teq_point exists_curve_col capacity_curve capacity_curve_supported
  pull_tinv_curve tle_curve capacity_add_smul_cost capacity_critical isCost_tcompress
  rank_tcompress capacity_ray_const capacity_add_ray_cost capacity_slope capacity_ray
  capacity_ray_of_pos capacity_ray_smul capacity_ray_cut capacity_curve_ray_cost)
end IsCost

end OAI.NumberTheory.BSD.RADCOM.HMat
