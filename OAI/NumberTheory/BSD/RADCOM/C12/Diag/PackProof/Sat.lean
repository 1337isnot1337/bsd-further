/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Graph
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkSub

/-!
# Neutrality and saturated subquotients

Given a witness, termwise saturation gives compatible W/V presentations
of both pieces. By recovery, these are admissible and pass to links;
degrees force the induced maps tight.
-/

set_option linter.unusedSectionVars false

public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L}
variable {f : D.G.Arr} {x y : D.G.Cut}

section Neutral

public theorem NL.neutral (n : P.NL) : D.Neutral P.tgt := by
  apply P.b.neutral
  filter_upwards [n.eq, P.ae] with i e h
  change V.Neutral (P.src i)
  exact e.symm ▸ F.neutral h.1

private theorem price_zero {xs : ι → W.G.Cut} (n : P.NL)
    (hc : P.g.Cut (fun i => F.g.cut (xs i)) x)
    (he : ∀ᶠ i in U, W.Clear (P.n i) (xs i)) :
    P.Price x 0 := by
  have e : ∀ᶠ i in U, V.Clear (P.src i) (F.g.cut (xs i)) := by
    filter_upwards [n.eq, he] with i e h using e.symm ▸ F.clear h
  exact Quote.price ⟨he,e.mono fun _ h => h.reg,hc,
    tendsto_const_nhds.congr' (e.mono fun _ h => h.eq.symm)⟩

public theorem NL.wit_iff_price (n : P.NL) : P.Wit x ↔ P.Price x 0 :=
  ⟨fun w =>
      let ⟨_,q⟩ := w.exists_quote
      price_zero n q.cut q.clear,
   fun p => p.wit ((NL.neutral n).le p.reg)⟩

private theorem of_price {t} (n : P.NL) (h : P.Price x t) : P.Wit x :=
  let ⟨_,_,q,_⟩ := h.exists_quote
  (NL.wit_iff_price n).mpr (price_zero n q.cut q.clear)

public theorem NL.plus (n : P.NL) (m : Q.NL) : (P + Q).NL := by
  constructor
  filter_upwards [n.eq,m.eq] with i a b
  change P.src i ⊞ Q.src i = _
  rw [a,b]
  exact (F.c.ob_plusT ..).symm

open Sheet.Arr

public theorem NL.zero : (0 : Pack F L).NL := ⟨Eventually.of_forall fun _ => F.c.ob_zero.symm⟩

public theorem NL.one : (1 : Pack F L).NL := ⟨Eventually.of_forall fun _ => F.c.ob_one.symm⟩

public theorem NL.mul (n : P.NL) (m : Q.NL) : (P * Q).NL := by
  constructor
  filter_upwards [n.eq,m.eq] with i a b
  change P.src i * Q.src i = _
  rw [a,b]
  exact (F.c.ob_mul (F.c.dom_all _) (F.c.dom_all _)).symm

public theorem NL.wit_of_cut {xs : ι → W.G.Cut} (n : P.NL)
    (hc : P.g.Cut (fun i => F.g.cut (xs i)) x) (he : (∀ᶠ i in U, W.Clear (P.n i) (xs i))) :
    P.Wit x := (NL.wit_iff_price n).mpr (price_zero n hc he)

public theorem NL.wit_iff (n : P.NL) :
    (P.Wit x ↔ ∃ xs : ι → W.G.Cut, P.g.Cut (fun i => F.g.cut (xs i)) x ∧
      (∀ᶠ i in U, W.Clear (P.n i) (xs i))) :=
  ⟨fun w =>
      let ⟨_,q⟩ := w.exists_quote
      ⟨_,q.cut,q.clear⟩,
     fun ⟨_, hc, he⟩ => (NL.wit_iff_price n).mpr (price_zero n hc he)⟩

public theorem NL.closed [Family F L] (n : P.NL) : IsClosed {x | P.Wit x} := by
  simp only [NL.wit_iff_price n]
  exact P.closed_price.preimage (continuous_id.prodMk continuous_const)

public theorem NL.clear (n : P.NL) (w : P.Wit x) : D.Clear P.tgt x :=
  ⟨w.reg, NL.neutral n, ((NL.neutral n).le w.reg).antisymm ((NL.wit_iff_price n).mp w).le⟩

public theorem NL.graph_iff (n : P.NL) (m : Q.NL) (on : (f :ₒ P.base ⟶ Q.base)) :
    (P.Graph Q f ↔ (P + Q).Wit f.graph) :=
  ⟨Graph.wit, fun w => Graph.price_iff.mpr
      ⟨on, by rw [(NL.neutral n).eq]; exact (NL.wit_iff_price (NL.plus n m)).mp w⟩⟩

public theorem NL.inf (n : P.NL) (hx : P.Wit x) (hy : P.Wit y) : P.Wit (x ⊓ y) :=
  let ⟨_, _, a, _, _⟩ := price_inf_sup hx.price hy.price
  of_price n a

public theorem NL.sup (n : P.NL) (hx : P.Wit x) (hy : P.Wit y) : P.Wit (x ⊔ y) :=
  let ⟨_, _, _, b, _⟩ := price_inf_sup hx.price hy.price
  of_price n b

public theorem NL.map (_n : P.NL) (m : Q.NL) (h : P.Graph Q f) (hx : P.Wit x) :
    Q.Wit (f.map x) := of_price m (h.price_map hx.price)

public theorem NL.comap (n : P.NL) (_m : Q.NL) (h : P.Graph Q f) (hy : Q.Wit x) :
    P.Wit (f.comap x) := of_price n (h.price_comap hy.price)

public theorem NL.tight (n : P.NL) (m : Q.NL) (h : P.Graph Q f) : P.Tight Q f := by
  have k := D.chart_integral.mpr h.integral
  refine ⟨h, k.tight_of_le D.chart_law ?_⟩
  have e : D.chart.d P.tgt = 0 := (D.deg_full _).trans (NL.neutral n).eq
  rw [e]
  exact add_nonpos ((NL.neutral n).le (k.ker D.chart_law)) ((NL.neutral m).le (k.im D.chart_law))

end Neutral

public theorem Sat.domain (w : P.Wit f.im) (hf : f.tgt = P.base) (m : f.Mono) :
    ∃ Q : Pack F L, Q.Tight P f ∧ (P.NL → Q.NL) := by
  obtain ⟨x,hx,h⟩ := Pack.wit_iff.mp w
  let y i := F.g.cut (x i)
  let n i := W.pre (P.n i) (x i)
  let b i := V.pre (P.src i) (y i)
  let a i := (V.η.ob (P.src i)).incl (y i)
  let g i := (W.η.ob (P.n i)).incl (x i)
  obtain ⟨l,ls,_,link⟩ : ∃ l : L.g.UPLink, l.src = (fun i => V.η.ob (b i)) ∧ l.tgt = f.src ∧
      l.Arr P.g a f := by
    refine P.g.exists_mono ?_ ⟨rfl,hf.trans P.b.eta_tgt⟩
      (Eventually.of_forall fun _ => Ob.mono_incl ..) m ?_
    · filter_upwards [h.ev, P.b.eta_src] with i r e
      rw [← e]; exact r.integral_incl.on
    · refine (h.cut.congr ?_).eq
      filter_upwards [h.ev] with i r using (Ob.im_incl r.le).symm
  have fit : Fit F U n b := by
    apply Fit.of_ae
    filter_upwards [hx,h.ev,P.ae] with i c r p
    refine ⟨c.neutral_pre, r.eta_pre.trans ?_⟩
    rw [p.2,c.reg.eta_pre,F.g.ob_subT c.le]
  let Q : Pack F L := ⟨L.mkBLink h.adm_pre l
    (Eventually.of_forall fun i => congrFun ls.symm i), n, fit⟩
  have graph : Q.Graph P f := by
    apply Linkable.graph
    refine ⟨g, a, link, ?_⟩
    filter_upwards [hx, h.ev, P.ae] with i c r p
    refine ⟨c.reg.integral_incl, r.integral_incl, ?_⟩
    dsimp only [a]
    rw [p.2]
    exact F.g.arr_inclT c.le
  refine ⟨Q, ⟨graph,(D.chart_integral.mpr graph.integral).tight_mono D.chart_law m ?_⟩, ?_⟩
  · have d : D.deg P.tgt f.im = D.d Q.tgt := tendsto_nhds_unique h.lim
      (Q.b.d.congr' (h.ev.mono fun _ r => r.d_pre))
    exact (d.trans (D.deg_full _).symm).le
  · intro pn
    constructor
    filter_upwards [pn.eq,hx] with i e c
    change V.pre (P.src i) _ = _
    rw [e]
    exact (F.ob_pre c.reg).symm

public theorem Sat.range (w : P.Wit f.ker) (hf : f.src = P.base) (m : f.Epi) :
    ∃ Q : Pack F L, P.Tight Q f ∧ (P.NL → Q.NL) := by
  obtain ⟨x,hx,h⟩ := Pack.wit_iff.mp w
  let y i := F.g.cut (x i)
  let n i := W.post (P.n i) (x i)
  let b i := V.post (P.src i) (y i)
  let a i := (V.η.ob (P.src i)).proj (y i)
  let g i := (W.η.ob (P.n i)).proj (x i)
  obtain ⟨l,ls,_,link⟩ : ∃ l : L.g.UPLink, l.src = (fun i => V.η.ob (b i)) ∧ l.tgt = f.tgt ∧
      P.g.Arr l a f := by
    refine P.g.exists_epi ?_ ⟨hf.trans P.b.eta_tgt,rfl⟩
      (Eventually.of_forall fun _ => Ob.epi_proj ..) m ?_
    · filter_upwards [h.ev, P.b.eta_src] with i r e
      rw [← e]; exact r.integral_proj.on
    · refine (h.cut.congr ?_).eq
      filter_upwards [h.ev] with i r using (Ob.ker_proj r.le).symm
  have fit : Fit F U n b := by
    apply Fit.of_ae
    filter_upwards [hx,h.ev,P.ae] with i c r p
    refine ⟨c.neutral_post, r.eta_post.trans ?_⟩
    rw [p.2,c.reg.eta_post,F.g.ob_quotT c.le]
  let Q : Pack F L := ⟨L.mkBLink h.adm_post l
    (Eventually.of_forall fun i => congrFun ls.symm i), n, fit⟩
  have graph : P.Graph Q f := by
    apply Linkable.graph
    refine ⟨g, a, link, ?_⟩
    filter_upwards [hx, h.ev, P.ae] with i c r p
    refine ⟨c.reg.integral_proj, r.integral_proj, ?_⟩
    dsimp only [a]
    rw [p.2]
    exact F.g.arr_projT c.le
  refine ⟨Q, ⟨graph,(D.chart_integral.mpr graph.integral).tight_epi D.chart_law m ?_⟩, ?_⟩
  · have d : D.d P.tgt - D.deg P.tgt f.ker = D.d Q.tgt := tendsto_nhds_unique (P.b.d.sub h.lim)
      (Q.b.d.congr' (h.ev.mono fun _ r => r.d_post))
    exact ((sub_eq_iff_eq_add'.mp (d.trans (D.deg_full _).symm)).symm.trans
      (D.deg_full _).symm).le
  · intro pn
    constructor
    filter_upwards [pn.eq,hx] with i e c
    change V.post (P.src i) _ = _
    rw [e]
    exact (F.ob_post c.reg).symm

private theorem dom_spec (hw : P.Wit f.im) (hf : f.tgt = P.base) (m : f.Mono)
    {A} (h : D.chart.Tight A P.tgt f) :
    let Q := Classical.epsilon (fun S : Pack F L =>
      S.tgt = A ∧ S.Graph P f ∧ (P.NL → S.NL))
    Q.tgt = A ∧ Q.Tight P f ∧ (P.NL → Q.NL) := by
  intro Q
  have q : Q.tgt = A ∧ Q.Graph P f ∧ (P.NL → Q.NL) := by
    obtain ⟨S, g, n⟩ := Sat.domain hw hf m
    apply Classical.epsilon_spec (p := fun S : Pack F L => S.tgt = A ∧ S.Graph P f ∧ (P.NL → S.NL))
    exact ⟨S,D.chart_isom_eq (g.tight.isom_src D.chart_law h m g.on.src),g.graph,n⟩
  exact ⟨q.1, ⟨q.2.1,by rw [q.1]; exact h⟩, q.2.2⟩

public theorem range_spec (hw : P.Wit f.ker) (hf : f.src = P.base) (m : f.Epi)
    {A} (h : D.chart.Tight P.tgt A f) :
    let Q := Classical.epsilon (fun S : Pack F L =>
      S.tgt = A ∧ P.Graph S f ∧ (P.NL → S.NL))
    Q.tgt = A ∧ P.Tight Q f ∧ (P.NL → Q.NL) := by
  intro Q
  have q : Q.tgt = A ∧ P.Graph Q f ∧ (P.NL → Q.NL) := by
    obtain ⟨S, g, n⟩ := Sat.range hw hf m
    apply Classical.epsilon_spec (p := fun S : Pack F L => S.tgt = A ∧ P.Graph S f ∧ (P.NL → S.NL))
    exact ⟨S,D.chart_isom_eq (g.tight.isom_tgt D.chart_law h m g.on.tgt),g.graph,n⟩
  exact ⟨q.1, ⟨q.2.1,by rw [q.1]; exact h⟩, q.2.2⟩

private theorem pre_spec (h : P.Wit x) :
    (P.pre x).tgt = D.pre P.tgt x ∧ (P.pre x).Tight P (P.base.incl x) ∧ (P.NL → (P.pre x).NL) :=
  dom_spec (f := P.base.incl x) (by rwa [Ob.im_incl h.le]) (by wt) (Ob.mono_incl ..)
    (D.chart_full.incl h.reg)

private theorem post_spec (h : P.Wit x) :
    (P.post x).tgt = D.post P.tgt x ∧ P.Tight (P.post x) (P.base.proj x) ∧ (P.NL → (P.post x).NL) :=
  range_spec (f := P.base.proj x) (by rwa [Ob.ker_proj h.le]) (by wt) (Ob.epi_proj ..)
    (D.chart_full.proj h.reg)

private theorem transport_spec (P : Pack F L) (hf : f.src = P.base) (i : f.Iso) :
    (P.transport f).tgt = D.transport P.tgt f ∧ P.Tight (P.transport f) f ∧
      (P.NL → (P.transport f).NL) :=
  range_spec (by rw [i.mono.ker]; exact P.wit_bot) hf i.epi
    (D.chart_full.move P.bundle hf i).toTight

public theorem Sat.pre_tgt (h : P.Wit x) : (P.pre x).tgt = D.pre P.tgt x := (pre_spec h).1

public theorem Sat.post_tgt (h : P.Wit x) : (P.post x).tgt = D.post P.tgt x := (post_spec h).1

public theorem Sat.incl (h : P.Wit x) : (P.pre x).Tight P (P.base.incl x) := (pre_spec h).2.1

public theorem Sat.proj (h : P.Wit x) : P.Tight (P.post x) (P.base.proj x) := (post_spec h).2.1

public theorem Sat.pre (n : P.NL) (h : P.Wit x) : (P.pre x).NL := (pre_spec h).2.2 n

public theorem Sat.post (n : P.NL) (h : P.Wit x) : (P.post x).NL := (post_spec h).2.2 n

public theorem Sat.transport_tgt (P : Pack F L) {f : D.G.Arr}
    (h : f.src = P.base) (i : f.Iso) :
    (P.transport f).tgt = D.transport P.tgt f := (transport_spec P h i).1

public theorem Sat.isom_transport (P : Pack F L) {f : D.G.Arr}
    (h : f.src = P.base) (i : f.Iso) :
    P.Isom (P.transport f) f := ⟨(transport_spec P h i).2.1, i⟩

public theorem Sat.transport (n : P.NL) (h : f.src = P.base) (i : f.Iso) :
    (P.transport f).NL := (transport_spec _ h i).2.2 n

export Sat (transport_tgt isom_transport)

namespace Wit
export Sat (pre_tgt post_tgt incl proj domain range)
end Wit

namespace NL
export Sat (pre post transport)
end NL

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
