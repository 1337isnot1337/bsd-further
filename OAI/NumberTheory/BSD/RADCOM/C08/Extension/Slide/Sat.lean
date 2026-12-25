/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Move
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Graph
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Basic

/-!
Sub and quotient slides from a witness.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Coh Filter Topology
namespace Diag
universe u

section
variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Here] [D.Here]
  {G : QGroup} {F : W.Strong V} {L : Joint U V D}
  {Φ : CoreAction W G}



section
omit [D.Here] [V.Here]
theorem subSlices {l : L.g.UPLink} {xs} {x} (h : l.Cut xs x) :
    l.Slices (l.sub xs) (fun i => (l.src i).subSlice (xs i)) (l.tgt.subSlice x) := by
  rw [← h.eq]
  exact ⟨.of_forall fun _ => Ob.valid_subSlice .., Ob.valid_subSlice ..,
    l.sub xs, Map.UPLink.Arr.incl l xs, Map.UPLink.Arr.id (l.sub xs)⟩

theorem quotSlices {l : L.g.UPLink} {xs} {x} (h : l.Cut xs x) :
    l.Slices (l.quot xs) (fun i => (l.src i).quotSlice (xs i)) (l.tgt.quotSlice x) := by
  rw [← h.eq]
  exact ⟨.of_forall fun _ => Ob.valid_quotSlice .., Ob.valid_quotSlice ..,
    l, Map.UPLink.Arr.id l, Map.UPLink.Arr.proj l xs⟩
end

section

local notation "η" => W.η.slice

variable {s : W.C.Slice} {x : W.G.Cut}

omit [W.Here] in
theorem clear_pull {A} (hs : W.Sat s) (ha : s.host = A) (h : W.Clear A (η s).lo)
    (hx : W.Clear s.obj x) : W.Clear A ((η s).pull x) := by
  subst A
  exact ⟨hs.reg_pull hx.toReg, h.neutral, by rw [hs.deg_pull hx.toReg, hx.eq, h.eq, add_zero]⟩

omit [W.Here] in
theorem lo_thenDo {t : W.C.Slice} (hs : W.Sat s) (ht : W.Sat t) (e : s.obj = t.host) :
    (η (s.thenDo t)).lo = (η s).pull (η t).lo :=
  ((hs.valid.flatten ht.valid e).map W.η).lo

omit [W.Here] in
theorem hi_thenDo {t : W.C.Slice} (hs : W.Sat s) (ht : W.Sat t) (e : s.obj = t.host) :
    (η (s.thenDo t)).hi = (η s).pull (η t).hi :=
  ((hs.valid.flatten ht.valid e).map W.η).hi

variable {A : W.C.Ob} (hx : W.Reg A x)
include hx

theorem lo_pre : (η (W.preSlice A x)).lo = ⊥ := by
  rw [hx.eta_preSlice, Ob.lo_subSlice]

theorem hi_pre : (η (W.preSlice A x)).hi = x := by
  rw [hx.eta_preSlice, Ob.hi_subSlice hx.le]

theorem lo_post : (η (W.postSlice A x)).lo = x := by
  rw [hx.eta_postSlice, Ob.lo_quotSlice hx.le]

theorem hi_post : (η (W.postSlice A x)).hi = (W.η.ob A).full := by
  rw [hx.eta_postSlice, Ob.hi_quotSlice]

theorem map_pre : F.g.slice (η (W.preSlice A x)) =
    (F.g.ob (W.η.ob A)).subSlice (F.g.cut x) := by
  rw [hx.eta_preSlice, F.g.slice_subSlice hx.le]

theorem map_post : F.g.slice (η (W.postSlice A x)) =
    (F.g.ob (W.η.ob A)).quotSlice (F.g.cut x) := by
  rw [hx.eta_postSlice, F.g.slice_quotSlice hx.le]

end

variable [FreeUl U]
variable {P Q : Pack F L} {x : D.G.Cut} {r : ι → W.G.Cut}

theorem clear_rec (hn : Q.NL) (hw : Q.Wit x)
    (he : ∀ᶠ i in U, W.Clear (Q.n i) (r i))
    (hc : Q.g.Cut (fun i => F.g.cut (r i)) x) :
    Q.b.Recover (fun i => F.g.cut (r i)) x := by
  have h : ∀ᶠ i in U, V.Clear (Q.src i) (F.g.cut (r i)) :=
    (hn.eq.and he).mono fun _ hi => hi.1.symm ▸ F.clear hi.2
  refine ⟨hc, hw.reg, h.mono fun _ hi => hi.toReg, ?_⟩
  rw [(hn.clear hw).eq]
  exact tendsto_const_nhds.congr' (h.mono fun _ hi => hi.eq.symm)

namespace Pack
variable {S : Pack F L} {f : D.G.Arr}

theorem of_mono (h : S.Tight P f) (g : Q.Tight P f) (m : f.Mono)
    (e : S.tgt = Q.tgt) : S.Same Q := by
  refine ⟨e, g.cancel_mono m ?_ ?_⟩
  · simp only [base, e]; wt
  · rw [Sheet.Arr.comp_id h.on.src]
    exact h.toGraph

theorem of_epi (h : P.Tight S f) (g : P.Tight Q f) (m : f.Epi)
    (e : S.tgt = Q.tgt) : S.Same Q := by
  refine ⟨e, h.cancel_epi m ?_ ?_⟩
  · simp only [base, e]; wt
  · rw [Sheet.Arr.id_comp h.on.tgt]
    exact g.toGraph

end Pack

theorem shadow_pre (hn : Q.NL) (hs : Q.Same P) (hw : P.Wit x)
    (he : ∀ᶠ i in U, W.Clear (Q.n i) (r i))
    (hc : Q.g.Cut (fun i => F.g.cut (r i)) x) :
    ∃ S : Pack F L, S.NL ∧ S.Same (P.pre x) ∧
      S.n = (fun i => W.pre (Q.n i) (r i)) ∧
      S.g = Q.g.sub (fun i => F.g.cut (r i)) := by
  have k := clear_rec hn (hs.symm.wit hw) he hc
  have e : ∀ᶠ i in U, k.pre.src i = F.c.ob (W.pre (Q.n i) (r i)) := by
    filter_upwards [hn.eq, he] with i a b
    unfold Pack.src at a
    simp only [k.src_pre]
    rw [a, F.ob_pre b.toReg]
  let S : Pack F L := ⟨k.pre, _, .of_ae ((he.and e).mono fun _ h =>
    ⟨h.1.neutral_pre, h.2.symm ▸ F.eta_ob _⟩)⟩
  have hsn : S.NL := ⟨e⟩
  refine ⟨S, hsn, ?_, rfl, rfl⟩
  have t : S.Tight Q (Q.base.incl x) := by
    apply Pack.linkTightNL hsn hn
      (fs := fun i => (W.η.ob (Q.n i)).incl (r i))
    · apply k.incl.congr
      filter_upwards [hn.eq, he] with i a b
      unfold Pack.src at a
      rw [F.g.arr_inclT b.le, a, F.eta_ob]
    · exact he.mono fun _ b => b.toReg.integral_incl
  rw [hs.base] at t
  refine Pack.of_mono ((Pack.Same.refl S).tight_congr hs t) hw.incl (Ob.mono_incl ..) ?_
  change D.pre Q.tgt x = _
  rw [hw.pre_tgt, hs.eq]

theorem shadow_post (hn : Q.NL) (hs : Q.Same P) (hw : P.Wit x)
    (he : ∀ᶠ i in U, W.Clear (Q.n i) (r i))
    (hc : Q.g.Cut (fun i => F.g.cut (r i)) x) :
    ∃ S : Pack F L, S.NL ∧ S.Same (P.post x) ∧
      S.n = (fun i => W.post (Q.n i) (r i)) ∧
      S.g = Q.g.quot (fun i => F.g.cut (r i)) := by
  have k := clear_rec hn (hs.symm.wit hw) he hc
  have e : ∀ᶠ i in U, k.post.src i = F.c.ob (W.post (Q.n i) (r i)) := by
    filter_upwards [hn.eq, he] with i a b
    unfold Pack.src at a
    simp only [k.src_post]
    rw [a, F.ob_post b.toReg]
  let S : Pack F L := ⟨k.post, _, .of_ae ((he.and e).mono fun _ h =>
    ⟨h.1.neutral_post, h.2.symm ▸ F.eta_ob _⟩)⟩
  have hsn : S.NL := ⟨e⟩
  refine ⟨S, hsn, ?_, rfl, rfl⟩
  have t : Q.Tight S (Q.base.proj x) := by
    apply Pack.linkTightNL hn hsn
      (fs := fun i => (W.η.ob (Q.n i)).proj (r i))
    · apply k.projG.congr
      filter_upwards [hn.eq, he] with i a b
      unfold Pack.src at a
      rw [F.g.arr_projT b.le, a, F.eta_ob]
    · exact he.mono fun _ b => b.toReg.integral_proj
  rw [hs.base] at t
  refine Pack.of_epi (hs.tight_congr (Pack.Same.refl S) t) hw.proj (Ob.epi_proj ..) ?_
  change D.post Q.tgt x = _
  rw [hw.post_tgt, hs.eq]

namespace Slide.Shows

variable {s : Slide F L G} {c : ι → ℝ} {B : ZSeq G ι → D.C.Ob} {v : ZSeq G ι → ι → W.G.Cut}
    (h : s.Shows Φ c P B)
include h

omit [D.Here] [FreeUl U] in
/-- Slicing the terms of a presentation once more presents the sliced objects. -/
theorem slice {R S : Pack F L} {C : ZSeq G ι → D.C.Ob} {l : ZSeq G ι → L.BLink}
    {k₀ : ι → W.C.Slice} {k : ZSeq G ι → ι → W.C.Slice} {t : D.G.Slice}
    (hR : Placed R C) (hS : S.NL) (same : S.Same R)
    (sat₀ : ∀ᶠ i in U, W.Sat (k₀ i) ∧ (s.clear i).obj = (k₀ i).host)
    (sat : ∀ z, ∀ᶠ i in U, W.Sat (k z i) ∧ (s.slice z i).obj = (k z i).host)
    (obj : ∀ᶠ i in U, (k₀ i).obj = S.n i)
    (clear : ∀ᶠ i in U, W.Clear (k₀ i).host (W.η.slice (k₀ i)).lo ∧
      W.Clear (k₀ i).host (W.η.slice (k₀ i)).hi)
    (lo : Dancing Φ U s.host fun z i => (s.interval z i).pull (W.η.slice (k z i)).lo)
    (hi : Dancing Φ U s.host fun z i => (s.interval z i).pull (W.η.slice (k z i)).hi)
    (src : ∀ z, ∀ᶠ i in U, (l z).src i = F.c.ob (rotated c z (fun i => (k z i).obj) i))
    (tgt : ∀ z, (l z).tgt = C z)
    (cut : ∀ z, (s.link z).g.Slices (l z).g (fun i => F.g.slice (W.η.slice (k z i))) t)
    (cut₀ : s.shadow.g.Slices S.g (fun i => F.g.slice (W.η.slice (k₀ i))) t) :
    Bare Φ c R C := by
  have hz (z) := (h.sat z).and (sat z)
  have h₀ := h.clear_sat.and sat₀
  have pull : ∀ᶠ i in U, ∀ y, W.Clear (k₀ i).host y → W.Clear (s.host i) ((s.pale i).pull y) := by
    filter_upwards [h₀, h.clear_host, h.clear_lo] with i a e b y hy
    exact clear_pull a.1 e b (a.2.2.symm ▸ hy)
  exact bare (s := ⟨s.host, fun i => (s.clear i).thenDo (k₀ i),
      fun z i => (s.slice z i).thenDo (k z i), S, l⟩) {
    hR with
    shadow_nl := hS
    shadow_same := same
    clear_host := h.clear_host
    clear_sat := h₀.mono fun _ a => a.1.thenDo a.2.1 a.2.2
    clear_obj := obj
    clear_lo := (h₀.and (pull.and clear)).mono fun _ ⟨a, q, b⟩ =>
      (lo_thenDo a.1 a.2.1 a.2.2).symm ▸ q _ b.1
    clear_hi := (h₀.and (pull.and clear)).mono fun _ ⟨a, q, b⟩ =>
      (hi_thenDo a.1 a.2.1 a.2.2).symm ▸ q _ b.2
    host := h.host
    sat z := (hz z).mono fun _ a => a.1.thenDo a.2.1 a.2.2
    lo := lo.changeCut fun z => (hz z).mono fun _ a => (lo_thenDo a.1 a.2.1 a.2.2).symm
    hi := hi.changeCut fun z => (hz z).mono fun _ a => (hi_thenDo a.1 a.2.1 a.2.2).symm
    src, tgt
    align z := (h.align z).flatten
      ((hz z).mono fun _ a => ((a.1.valid.flatten a.2.1.valid a.2.2).map W.η).map F.g)
      (h₀.mono fun _ a => ((a.1.valid.flatten a.2.1.valid a.2.2).map W.η).map F.g)
      (cut z) cut₀ }

variable (hw : P.Wit x) (w : s.Witness Φ c x r v)
include hw w

public theorem bare_pre :
    Bare Φ c (P.pre x) (fun z => D.pre (B z) x) := by
  obtain ⟨S, ns, ss, ne, ge⟩ := shadow_pre h.shadow_nl h.shadow_same hw
    ((h.clear_obj.and w.clear).mono fun _ k => k.1 ▸ k.2) w.clear_cut
  have reg (z) : D.Reg (B z) x := h.tgt z ▸ (w.recover z).reg
  refine h.slice (k := fun z i => W.preSlice (s.slice z i).obj (v z i))
    (k₀ := fun i => W.preSlice (s.clear i).obj (r i)) (l := fun z => (w.recover z).pre)
    (t := s.shadow.g.tgt.subSlice x)
    ⟨h.nl.pre hw, fun z => (reg z).bundle_pre, fun z => ?_⟩ ns ss
    (w.clear.mono fun _ k => ⟨k.toReg.preSlice, rfl⟩)
    (fun z => (w.reg z).mono fun _ k => ⟨k.preSlice, rfl⟩) ?_ ?_
    (h.lo.changeCut fun z => (w.reg z).mono fun _ k => by rw [lo_pre k]; rfl)
    (w.dancing.changeCut fun z => (w.reg z).mono fun _ k => by rw [hi_pre k])
    (fun z => ?_) (fun z => congrArg (D.pre · x) (h.tgt z)) (fun z => ?_) ?_
  · rw [Pack.base, hw.pre_tgt, hw.reg.eta_pre, (reg z).eta_pre, h.eta]
  · exact h.clear_obj.mono fun i e => (congrArg (W.pre · (r i)) e).trans (congrFun ne i).symm
  · exact w.clear.mono fun _ k => by
      rw [lo_pre k.toReg, hi_pre k.toReg]; exact ⟨k.neutral.clear_bot, k⟩
  · filter_upwards [h.src z, w.reg z, w.shifted z] with i e a b
    change V.pre ((s.link z).src i) (F.g.cut (v z i)) = _
    rw [e, ← F.ob_pre b]
    exact congrArg F.c.ob ((W.place none).pre_shift _ a)
  · have hl := subSlices (w.recover z).cut
    rw [(h.align z).eq] at hl
    refine hl.congr ?_
    filter_upwards [w.reg z, (h.align z).src.eq] with i b e
    rw [map_pre b, e]; rfl
  · rw [ge]
    refine (subSlices w.clear_cut).congr ?_
    filter_upwards [w.clear, (h.align 1).tgt.eq] with i b e
    rw [map_pre b.toReg, e]; rfl

public theorem bare_post :
    Bare Φ c (P.post x) (fun z => D.post (B z) x) := by
  obtain ⟨S, ns, ss, ne, ge⟩ := shadow_post h.shadow_nl h.shadow_same hw
    ((h.clear_obj.and w.clear).mono fun _ k => k.1 ▸ k.2) w.clear_cut
  have reg (z) : D.Reg (B z) x := h.tgt z ▸ (w.recover z).reg
  refine h.slice (k := fun z i => W.postSlice (s.slice z i).obj (v z i))
    (k₀ := fun i => W.postSlice (s.clear i).obj (r i)) (l := fun z => (w.recover z).post)
    (t := s.shadow.g.tgt.quotSlice x)
    ⟨h.nl.post hw, fun z => (reg z).bundle_post, fun z => ?_⟩ ns ss
    (w.clear.mono fun _ k => ⟨k.toReg.postSlice, rfl⟩)
    (fun z => (w.reg z).mono fun _ k => ⟨k.postSlice, rfl⟩) ?_ ?_
    (w.dancing.changeCut fun z => (w.reg z).mono fun _ k => by rw [lo_post k])
    (h.hi.changeCut fun z => ((h.sat z).and (w.reg z)).mono fun _ k => by
      rw [hi_post k.2]; exact k.1.eta.pull_full.symm)
    (fun z => ?_) (fun z => congrArg (D.post · x) (h.tgt z)) (fun z => ?_) ?_
  · rw [Pack.base, hw.post_tgt, hw.reg.eta_post, (reg z).eta_post, h.eta]
  · exact h.clear_obj.mono fun i e => (congrArg (W.post · (r i)) e).trans (congrFun ne i).symm
  · exact w.clear.mono fun _ k => by
      rw [lo_post k.toReg, hi_post k.toReg]; exact ⟨k, k.neutral.clear_full⟩
  · filter_upwards [h.src z, w.reg z, w.shifted z] with i e a b
    change V.post ((s.link z).src i) (F.g.cut (v z i)) = _
    rw [e, ← F.ob_post b]
    exact congrArg F.c.ob ((W.place none).post_shift _ a)
  · have hl := quotSlices (w.recover z).cut
    rw [(h.align z).eq] at hl
    refine hl.congr ?_
    filter_upwards [w.reg z, (h.align z).src.eq] with i b e
    rw [map_post b, e]; rfl
  · rw [ge]
    refine (quotSlices w.clear_cut).congr ?_
    filter_upwards [w.clear, (h.align 1).tgt.eq] with i b e
    rw [map_post b.toReg, e]; rfl

end Slide.Shows
end
end Diag

end OAI.NumberTheory.BSD.RADCOM
