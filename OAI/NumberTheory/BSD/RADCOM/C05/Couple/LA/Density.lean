/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Response
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.SlotBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Shear
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory

/-!
# Extension from dense tests to all widths, with padding

A spectator with zero pairing is invisible, even if its supporting
subspace varies. Thus it suffices to approximate active widths from
below. Monotonicity and the deficit inequality give an explicit bracket
of length one minus the relative determinant.

Any test on active + pad region already splits as active width + width on a
suitable complementary pad, by shorting.

-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology
open scoped Classical

variable {k : Kinds}

namespace Density

section Split

theorem shape_split {a s : Shape k} (h : a.Fits s) : ∃ b d, a.Same b ∧ b + d = s ∧ b.Apart d := by
  have hc : s.I.IsCost a.I := ⟨s.nonneg, a.nonneg, h⟩
  let T := s.I.tinv a.I s.I
  have ht : k.Width false T := HMat.Graded.tinv s.width a.width s.width
  let d : Shape k := ⟨
    T.pull s.I.mat,
    HMat.pull_nonneg (hc.tinv_nonneg hc.capacity_self_pos) _,
    HMat.Graded.pull ht s.width
  ⟩
  let P := T.mat * s.I.mat
  have pt : P * s.I.tproj a.I = s.I.tproj a.I := hc.tinv_mul hc.capacity_self_pos
  have de : d.I.mat = s.I.mat * P := by simp [d, P, QMat.mul_assoc]
  let Q := s.I.mat.rowProj - P
  let B := s.I - d.I
  have be : B.mat = s.I.mat * Q := by simp [B, Q, QMat.mul_sub, de]
  have aq : a.I.mat * Q = a.I.mat := by
    have : a.I.mat * T.mat = 0 := hc.tinv_tangent _
    simp [Q, QMat.mul_sub, h.mul_rowProj, P, ← QMat.mul_assoc, this]
  have ba : B.mat.RowLE a.I.mat := by
    have ht0 : B.mat * s.I.tproj a.I = 0 := by
      change (s.I.mat - d.I.mat) * _ = 0
      rw [QMat.sub_mul, de, QMat.mul_assoc, pt, sub_self]
    have hs : B.mat.RowLE s.I.mat := by
      rw [HMat.rowLE_iff_colLE, be]
      exact QMat.mul_colLE ..
    rw [HMat.tproj, QMat.mul_sub, hs.mul_rowProj, sub_eq_zero] at ht0
    exact QMat.rowLE_iff_mul_rowProj.mpr ht0.symm
  have ab : a.I.mat.RowLE B.mat := by simpa only [aq, ← be] using h.mul_right Q
  have bq : B.mat * Q = B.mat := by
    obtain ⟨C, he⟩ := ba
    rw [he, QMat.mul_assoc, aq]
  have bn : 0 ≤ B := by
    have he : s.I.pull Q = B := by
      apply HMat.ext
      have had := congrArg QMat.adj be
      simp only [QMat.adj_mul, HMat.adj_mat] at had
      rw [HMat.mat_pull, ← had, bq]
    exact he ▸ HMat.pull_nonneg s.nonneg Q
  refine ⟨
    ⟨B, bn, s.width.sub d.width⟩,
    d,
    ⟨ab, ba⟩,
    Shape.ext (sub_add_cancel ..),
    QMat.disjoint_rowSpace_iff_split.mpr ⟨Q, bq, ?_⟩
  ⟩
  have : d.I.mat = s.I.mat - B.mat := (sub_sub_cancel ..).symm
  rw [this, QMat.sub_mul, bq, ← be, sub_self]

theorem slot_split
    {A R S : Slot k} (hr : R.pair = 0) (hi : (A + R).Independent) (hs : (A + R).Same S)
    : ∃ L D, A.Same L ∧ D.pair = 0 ∧ S.Same (L + D) ∧ (L + D).width = S.width := by
  obtain ⟨b, d, hab, he, ha⟩ :=
    shape_split ((Shape.fits_add_left A.shape R.shape).trans hs.shape.fits)
  let L := A.rewidth b.I
  obtain ⟨hl, hle⟩ : A.Same L ∧ L.shape = b := Slot.rewidth_spec hab
  have hsum : (L + Slot.bare d).shape = S.shape := by rw [Slot.shape_add, hle, Slot.shape_bare, he]
  have hin : (L + Slot.bare d).Independent :=
    Slot.independent_add_bare (hi.left.congr hl) (hle.symm ▸ ha)
  refine ⟨L, Slot.bare d, hl, Slot.pair_bare _, ⟨.of_eq hsum.symm, ?_, ?_⟩, congrArg Shape.I hsum⟩
  · rw [← hs.pair, Slot.pair_add, Slot.pair_add, hr, Slot.pair_bare, hl.pair]
  · rw [← (hi.congr hs).dim, ← hin.dim, hsum]

end Split

/-! ## Changing pads -/

variable {L M D E : Slot k}
variable {ad : Slot k → Prop} {v : Slot k → Slot k → ℝ}

theorem split_volume (r : Response ad v) (hd : D.pair = 0) (h : ad (L + D))
    : v (L + D) 0 = v L D := by
  have hf : v D L = 1 := r.full (by rwa [add_comm]) hd
  have h0 : ad (L + D + 0) := by rwa [add_zero]
  apply le_antisymm
  · simpa using r.split_upper h0
  · simpa [hf] using r.split_lower h0

public theorem change_pad
    (r : Response ad v) (hd : D.pair = 0) (he : E.pair = 0) (h : ad (L + D))
    (hs : (L + D).Same (L + E)) : v L D = v L E := by
  simpa using le_antisymm
    (ShearProof.comparison r (R := 0) (by rwa [add_zero]) hs (.inl hd) (.refl ..))
    (ShearProof.comparison r (R := 0) (by rw [add_zero]; exact r.change h hs)
      hs.symm (.inl he) (.refl ..))

/-! ## Determinant prediction -/

@[expose]
public def pred (c : ℝ) (L : Slot k) : ℝ := L.width.relDelta (L.width + c • L.pair)

public theorem pred_unpaired (c : ℝ) (hd : L.pair = 0) : pred c L = 1 := by
  rw [pred, hd, smul_zero, add_zero, HMat.relDelta_self L.nonneg]

public theorem pred_add (c : ℝ) (hi : (L + M).Independent)
    : pred c (L + M) = pred c L * pred c M := by
  have hw (L : Slot k) : (L.width + c • L.pair).mat.RowLE L.width.mat :=
    (QMat.RowLE.refl _).add (L.pairing.rowLE.smul c)
  have h :=
    (HMat.isCost_zero L.nonneg).capacity_sum (HMat.isCost_zero M.nonneg) hi.apart (hw L) (hw M)
  simp only [add_zero, HMat.capacity_zero_cost] at h
  rw [pred, Slot.width_add, Slot.pair_add, smul_add, add_add_add_comm, h]
  rfl

public theorem pred_sum
    {ι : Type*} (c : ℝ) (s : Finset ι) (f : ι → Slot k) (hi : (∑ i ∈ s, f i).Independent)
    : pred c (∑ i ∈ s, f i) = ∏ i ∈ s, pred c (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using pred_unpaired (L := (0 : Slot k)) c rfl
  | @insert i s h ih =>
    rw [Finset.sum_insert h] at hi ⊢
    rw [pred_add c hi, ih hi.right, Finset.prod_insert h]

theorem continuous_relDelta (L : Slot k) : Continuous L.width.relDelta := by
  unfold HMat.relDelta; fun_prop

/-- Dense tests on active region. -/
@[expose]
public def Thick (A : Slot k) (test : Slot k → Prop) : Prop :=
  ∀ L, A.Same L → L.width ∈ closure {W | ∃ S, A.Same S ∧ test S ∧ W = S.width}

variable {A : Slot k} {test : Slot k → Prop}

theorem lower_test (ht : Thick A test) (hL : A.Same L)
    {U : Set (HMat ℕ)} (hu : U ∈ 𝓝 L.width) :
    ∃ M, A.Same M ∧ test M ∧ M.width ≤ L.width ∧ M.width ∈ U := by
  obtain ⟨V, hv, ho, hl⟩ := mem_nhds_iff.mp hu
  have hscale : {t : ℝ | 0 < t ∧ t • L.width ∈ V} ∈ 𝓝 1 :=
    inter_mem (Ioi_mem_nhds one_pos)
      ((continuous_id'.smul continuous_const).continuousAt (ho.mem_nhds (by simpa)))
  obtain ⟨a, b, ⟨ha, hb⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hscale
  obtain ⟨t, hta, ht1⟩ := exists_rat_btwn ha
  obtain ⟨ht0, htv⟩ := hs (show (t : ℝ) ∈ Set.Ioo a b from ⟨hta, ht1.trans hb⟩)
  obtain ⟨N, hN, he⟩ := ShearProof.scale L (show 0 < t by exact_mod_cast ht0)
  rw [← he] at htv
  have hp : L.width.Strict (L.width - N.width) := by
    rw [he]; simpa [sub_smul] using L.width.strict_smul_self (sub_pos.mpr ht1)
  have hopen : IsOpen {W | 0 < L.width.relDelta (L.width - W)} :=
    isOpen_lt continuous_const ((continuous_relDelta L).comp (continuous_const.sub continuous_id))
  obtain ⟨W, ⟨hw, hp'⟩, M, hm, hm', rfl⟩ :=
    mem_closure_iff.mp (ht N (hL.trans hN)) _ (ho.inter hopen)
      ⟨htv, (HMat.relDelta_pos L.nonneg (L.valid_width.sub hN.valid_width).rowLE).mpr hp⟩
  have v := L.valid_width.sub (hL.symm.trans hm).valid_width
  exact ⟨M, hm, hm', sub_nonneg.mp (((HMat.relDelta_pos L.nonneg v.rowLE).mp hp').nonneg
    L.nonneg), hv hw⟩

/--
If prediction holds on dense tests on active slot, it holds everywhere,
including after changing widths involving pad.
-/
public theorem extend
    {R S : Slot k}
    (ht : Thick A test) (hr : R.pair = 0) (hs : (A + R).Same S)
    {ι : Type*} [Nonempty ι]
    {l : Filter ι} {ad : ι → Slot k → Prop} {v : ι → Slot k → Slot k → ℝ} {c : ℝ}
    (r : ∀ i, Response (ad i) (v i)) (ha : ∀ i, ad i (A + R))
    (h : ∀ M, A.Same M → test M → Tendsto (fun i => v i M R) l (𝓝 (pred c M)))
    : Tendsto (fun i => v i S 0) l (𝓝 (pred c S)) := by
  have i := Classical.ofNonempty (α := ι)
  have hi := (r i).independent (ha i)
  obtain ⟨L, D, hL, hd, hs', he⟩ := slot_split hr hi hs
  have hld := hs.trans hs'
  have ha' (i) := (r i).change (ha i) hld
  have pe : pred c S = pred c L :=
    calc
      pred c S
        = pred c (L + D) := by rw [pred, pred, hs'.pair, he]
      _ = pred c L := by rw [pred_add c (hi.congr hld), pred_unpaired c hd, mul_one]
  have ve (i) : v i S 0 = v i L R := by
    refine Eq.trans ?_ (change_pad (r i) hd hr (ha' i) (hld.symm.trans (hL.add_right R)))
    rw [← split_volume (r i) hd (ha' i)]
    exact le_antisymm ((r i).mono (by rw [add_zero]; exact (r i).change (ha i) hs) hs' he.ge)
      ((r i).mono (by rw [add_zero]; exact ha' i) hs'.symm he.le)
  rw [pe, funext ve]
  refine tendsto_def.2 fun U hu => ?_
  obtain ⟨x, y, ⟨hx, hy⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  let f := fun W => L.width.relDelta (W + c • L.pair)
  have hf : Continuous f := (continuous_relDelta L).comp (continuous_id.add continuous_const)
  have ho : IsOpen {W | x < f W ∧ f W + 1 - L.width.relDelta W < y} :=
    (isOpen_lt continuous_const hf).inter
      (isOpen_lt ((hf.add continuous_const).sub (continuous_relDelta L)) continuous_const)
  obtain ⟨M, hm, hm', hle, hx', hy'⟩ := lower_test ht hL (ho.mem_nhds
    ⟨hx, by simpa [HMat.relDelta_self L.nonneg, f, pred] using hy⟩)
  have hLM := hL.symm.trans hm
  let d := L.width.relDelta M.width
  have heq : f M.width = d * pred c M := by
    unfold f; rw [hLM.pair]; exact hLM.shape.relDelta _
  rw [heq] at hx' hy'
  have lim := (h M hm hm').const_mul d
  filter_upwards [lim.eventually (lt_mem_nhds hx'),
    ((lim.add_const 1).sub_const d).eventually (gt_mem_nhds hy')] with i lo up
  have had := (r i).change (ha i) (hm.add_right R)
  have hd : d ≤ 1 := by
    simpa [Shape.cap_empty, d, Slot.width, HMat.relDelta_self L.shape.nonneg] using
      L.shape.face_empty.cap_mono hle
  have hdef := mul_le_mul_of_nonneg_left ((r i).deficit had hLM.symm hle) hLM.relDelta_pos.le
  rw [← mul_assoc, ← hLM.shape.relDelta, HMat.relDelta_self L.nonneg, one_mul] at hdef
  refine sub ⟨lo.trans_le ((mul_le_of_le_one_left ((r i).bounds had).1 hd).trans
    ((r i).mono had hLM.symm hle)), lt_of_le_of_lt ?_ up⟩
  change v i L R ≤ d * v i M R + 1 - d
  unfold d; linarith only [hdef]

end Density

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
