/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetBase
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Marker
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerProof
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HWallsProof
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Match
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Defs
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.AxisImageProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ActBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.WallDomain
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.PacketMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Horizontal
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin

/-!
# Horizontal packets and rectangles

On diagonal widths, axis packets are unary packets with
spectators, and coincide with axis wall images. Compatible fan families.

A matched-wall containment in a rectangle is given by
`W.act_wall_matched` and `W.actAt_wall_matched`.

For unary shortening statements see `Shorten`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet LitMult

/--
Matching for the horizontal wall rule.

Sites restricted to dyadic. Axis set `t` supports the row, and can be
smaller than all axes. No clipping needed for the sum condition, i.e.
we don't require that depths be at most their widths.
-/
public structure MatchedWall
    (E : Curve) (a : Color)
    (s t : Finset ℕ) (v : QRow ℕ) (j : (a.curve E).Point KB) (r : ℚ) (g : ℕ → (a.curve E).Point KB)
    (d : ℕ → ℝ)
    : Prop where
  sub : t ⊆ s
  axes : ∀ i ∈ t, color i = a
  ray : v.HorizontalRay a t
  site : j ∈ (a.curve E).dyadic
  nonneg : 0 ≤ r
  sites : ∀ i ∈ t, g i ∈ (a.curve E).dyadic
  matched : E.Matches a t v j g
  depths : ∀ i ∈ t, 0 ≤ d i
  total : ∑ i ∈ t, d i ≤ r

namespace Coh

open HMat Sheet Arr Ob Cut LitMult Filter
open scoped Topology

open HJetProof

variable {s t : Finset ℕ} {i : ℕ} {a : Color} {A B : HMat ℕ}
variable {r : ℚ} {p : Nat.Primes} {h : ℝ}
private lemma axisAdm {E : Curve} {P : (a.curve E).Point KB}
    (hc : color i = a) (hp : IsOfFinAddOrder P) (hr : 0 ≤ r) :
    Adm (r • diagId {i}) (wall E a (QMat.unitRow i) P r) := by
  rw [← QMat.sq_unitRow]
  exact (QMat.HorizontalRay.unitRow (Finset.mem_singleton_self i) hc).adm hp hr

variable (W : Coh) [W.Coords] (E : Curve) {P : (a.curve E).Point KB}

public lemma act_axis_im (ha : A.DP s) (hi : i ∈ s) (hc : color i = a)
    (hp : IsOfFinAddOrder P) (hr : 0 ≤ r) (lt : (r : ℝ) < A.diagonal i) :
    (W.act E (A - r • diagId {i}) A (wall E a (QMat.unitRow i) P r)).im =
      W.hjet E a A i P r := by
  obtain ⟨q,B,hq,hB,e,rfl⟩ := splitAxis ha hi
  rw [e] at lt
  have hrq : r < q := Rat.cast_lt.mp lt
  have ad := axisAdm hc hp hr
  have h := W.act_tensor (axis i (sub_pos.mpr hrq)).toPD (axis i hq).toPD hB.toPD hB.toPD
    (by simp) (by rwa [_root_.sub_smul, sub_sub_cancel]) (by rw [sub_self]; exact .one)
    (m := wall E a (QMat.unitRow i) P r) (n := 1)
  rw [mul_one] at h
  rw [hjet, e, Rat.cast_smul_eq_qsmul, add_sub_cancel_left,
    add_sub_right_comm, ← _root_.sub_smul, h, W.act_one E hB.toPD, im_mul, im_id,
    W.act_wall_singleton E hc hp hr hrq]

public lemma actAt_axis_im (gp : E.Good p) (hh : 0 ≤ h)
    (ha : A.DP s) (hi : i ∈ s) (hc : color i = a)
    (hp : P ∈ (a.curve E).dyadic) (hr : 0 ≤ r) (lt : (r : ℝ) < A.diagonal i) :
    (W.actAt E p h (A - r • diagId {i}) A (wall E a (QMat.unitRow i) P r)).im =
      W.hjetAt E a p h A i P r := by
  have e := W.spec_act_wall_im E gp hh (subStep ha hi lt).toPD
    (QMat.HorizontalRay.unitRow hi hc) hp hr
  rw [QMat.sq_unitRow, sub_add_cancel,
    act_axis_im W E ha hi hc ((a.curve E).dyadic_le_tors hp) hr lt] at e
  exact e.symm

public lemma act_hjet (ha : A.DP s) (hb : B.DP s) (hab : A ≤ B) (hi : i ∈ s)
    (hc : color i = a) {m : LitMult E} (hm : Adm (B-A) m) (hp : IsOfFinAddOrder P) :
    ∀ b, (W.act E A B m).map (W.hjet E a A i P b) ≤ W.hjet E a B i P b := by
  apply (fan_hjet W E ha hi).map_le_from_rat (by simp) ((fan_hjet W E hb hi).anti P)
  intro r hr l
  have k := l.trans_le (diagonal_mono hab i)
  have e := (sub_sub_sub_cancel_right B A (r • diagId {i})).symm
  rw [← act_axis_im W E ha hi hc hp hr l, ← act_axis_im W E hb hi hc hp hr k,
    ← im_comp, W.act_central (subStep ha hi l).toPD ha.toPD (subStep hb hi k).toPD hb.toPD e
      (by rw [sub_sub_cancel]; exact axisAdm hc hp hr) (e ▸ hm)]
  exact im_comp_le_im ..

public lemma mark_hjet (T : OAI.NumberTheory.BSD.RADCOM.Tower) [T.Laws] [T.Levels] [T.Bridge]
    (ha : A.DP s) (hb : B.DP s) (hi : i ∈ s) (hc : color i = a)
    {x} (hx : x ∈ T.H (B-A)) {j} (hj : IsOfFinAddOrder j) (b) :
    (W.η.arr (W.mark T A B x)).map (W.hjet T.E a A i j b) ≤ W.hjet T.E a B i j b := by
  rw [W.eta_mark T ha.toPD hb.toPD hx]
  have ad := T.adm_baseMult (hb.allowed.sub ha.allowed) hx
  by_cases e : x = 0
  · subst x
    have := W.act_smul 0 ha.toPD hb.toPD ad
    rw [map_zero, _root_.zero_smul, Arr.zero_smul] at this
    rw [map_zero, this]
    simp
  exact act_hjet W _ ha hb (sub_nonneg.mp (T.nonneg hx e)) hi hc ad hj b

open CategoryTheory AG.Space in
public lemma deck_hjet (ha : A.DP s) (hi : i ∈ s) (hc : color i = a)
    {t : pt KB ⟶ E.world} (ht : IsOfFinAddOrder t) (hp : IsOfFinAddOrder P)
    {Δ} (he : t ≫ E.row kbI a color (QMat.unitRow i) = (a.curve E).points KB Δ) :
    ∀ b, (W.η.arr (W.deck E A t)).map (W.hjet E a A i P b) = W.hjet E a A i (P-Δ) b := by
  apply (fan_hjet W E ha hi).map_eq_from_rat (by simp)
    (W.η.iso_arrT (W.deck_iso E ha.toPD ht)).mono
  have hq : IsOfFinAddOrder (P-Δ) := by
    apply (a.curve E).tors.sub_mem hp
    change IsOfFinAddOrder Δ
    obtain ⟨n, hn, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,((a.curve E).points KB).injective ?_⟩
    have add := E.row_additive kbI a color (QMat.unitRow i)
    rw [map_nsmul, map_zero, ← he, ← add.nsmul_comp, hz, add.zero_comp]
  intro r hr lt
  have hb := (subStep ha hi lt).toPD
  have ad : Adm (A - (A - r • diagId {i})) (wall E a (QMat.unitRow i) P r) := by
    rw [sub_sub_cancel]
    exact axisAdm hc hp hr
  have e := deck_wall E (QMat.HorizontalRay.unitRow hi hc).integral hp hr ht he
  rw [QMat.sq_unitRow, ← sub_sub_cancel A (r • diagId {i})] at e
  rw [← act_axis_im W E ha hi hc hp hr lt, ← act_axis_im W E ha hi hc hq hr lt,
    ← im_comp, W.deck_act hb ha.toPD ad ht, W.act_congr hb ha.toPD (ad.deck ht) e]
  exact im_comp_le_im ..

variable {v : QRow ℕ} {g : ℕ → (a.curve E).Point KB} {d : ℕ → ℝ}

public lemma act_wall_matched (ha : A.DP s) (hb : (A - r • v.sq).PD s)
    (m : MatchedWall E a s t v P r g d) :
    (W.act E (A - r • v.sq) A (wall E a v P r)).im ≤
      t.sup fun i => W.hjet E a A i (g i) (d i) := by
  classical
  choose! u nonneg lt le lim using fun i hi =>
    (fan_hjet W E ha (m.sub hi)).tendsto_cut_of_rat (g i) (m.depths i hi)
  refine ge_of_tendsto' (Tendsto.finset_sup_nhds_apply lim) ?_
  intro n
  let b i := u i n
  have hlt : ∀ i ∈ t, (b i : ℝ) < A.diagonal i := fun i hi => lt i hi n
  have sum : ∑ i ∈ t, b i ≤ r := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_sum]
    exact (Finset.sum_le_sum fun i hi => le i hi n).trans m.total
  have hp : IsOfFinAddOrder P := (a.curve E).dyadic_le_tors m.site
  have hg (i) (hi : i ∈ t) : IsOfFinAddOrder (g i) :=
    (a.curve E).dyadic_le_tors (m.sites i hi)
  have geo := imgLE_matched E m.sub m.axes m.ray.integral m.ray.cols m.ray.ne
    hp hg m.matched m.nonneg (fun i hi => nonneg i hi n) sum ha.toPD (by
      simpa only [QMat.sq_unitRow] using (subSteps ha m.sub hlt).toPD)
  simp only [QMat.sq_unitRow] at geo
  apply (W.act_image_le ha.toPD hb
    (fun i => (subStep ha (m.sub i.property) (hlt _ i.property)).toPD)
    (m.ray.adm hp m.nonneg)
    (fun i => axisAdm (m.axes _ i.property) (hg _ i.property) (nonneg _ i.property n)) geo).trans
  apply Finset.sup_le
  rintro ⟨i,hi⟩ -
  rw [act_axis_im W E ha (m.sub hi) (m.axes _ hi) (hg _ hi) (nonneg _ hi n) (hlt _ hi)]
  exact Finset.le_sup (f := fun i => W.hjet E a A i (g i) (b i)) hi

public lemma actAt_wall_matched (gp : E.Good p) (hh : 0 ≤ h) (ha : A.DP s) (hb : (A - r • v.sq).PD s)
    (m : MatchedWall E a s t v P r g d) :
    (W.actAt E p h (A - r • v.sq) A (wall E a v P r)).im ≤
      t.sup fun i => W.hjetAt E a p h A i (g i) (d i) := by
  rw [← spec_hjet_rect W E gp hh ha m.sub g d m.sites]
  have sp := W.spec_act p hh hb ha.toPD (m := wall E a v P r) (by
    rw [sub_sub_cancel]
    exact m.ray.adm ((a.curve E).dyadic_le_tors m.site) m.nonneg)
  have h' := sp.map_spec (W.extended _) le_rfl (Finset.sup_le fun i hi =>
    hjet_le W E ha (m.sub hi) ..) (by rw [map_full (by simp)]; exact act_wall_matched W E ha hb m)
  rwa [(W.place p).spec_full hh sp.left, map_full (by simp)] at h'

end Coh
end OAI.NumberTheory.BSD.RADCOM
