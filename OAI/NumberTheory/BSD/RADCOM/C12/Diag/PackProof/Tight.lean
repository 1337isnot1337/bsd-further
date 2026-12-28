/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Graph
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight

/-!
# Tight arrows, isometries, and `Same`

The pricing rule specializes to transport on the interval
from kernel to image. In particular, we have witnessed-arrow
cancellation analogous to the Chart calculus.
-/

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable {F : W.Strong V} {L : Joint U V D}
variable {P Q : Pack F L}
open Sheet.Arr
variable {R S : Pack F L} {f g : D.G.Arr} {x y : D.G.Cut} {t : ℝ}

private theorem d_eq (A : D.C.Ob) : D.chart.d A = D.d A := D.deg_full _

private theorem Graph.ci (h : P.Graph Q f) : D.chart.Integral P.tgt Q.tgt f :=
  D.chart_integral.mpr h.integral

section Tight

public theorem Tight.id (P : Pack F L) : P.Tight P P.base.id :=
  ⟨.id P, (D.chart_law.isom_id P.bundle).toTight⟩

public theorem Tight.plus (hf : P.Tight Q f) (hg : R.Tight S g) :
    (P + R).Tight (Q + S) (f ⊞ g) :=
  ⟨hf.graph.plus hg.graph, hf.tight.plus D.chart_law hg.tight⟩

public theorem Tight.mul (hf : P.Tight Q f) (hg : R.Tight S g) :
    (P * R).Tight (Q * S) (f * g) := by
  obtain ⟨i,a⟩ := D.chart_tight.mp hf.tight
  obtain ⟨j,b⟩ := D.chart_tight.mp hg.tight
  refine ⟨hf.graph.mul hg.graph, D.chart_tight.mpr ⟨i.mul j, ?_⟩⟩
  rw [tgt_mul,tgt_mul,i.lift_mul j, im_mul]
  exact a.mul b Q.bundle S.bundle

private theorem price_comap (h : P.Tight Q f) (hy : y ≤ f.im) :
    P.Price (f.comap y) (D.deg P.tgt f.ker + t) ↔ Q.Price y t := by
  constructor
  · intro hx
    have a := h.graph.price_map hx
    rwa [map_comap_of_le hy, inf_eq_right.mpr (ker_le_comap ..), add_sub_cancel_left] at a
  · intro hy'
    have a := h.graph.price_comap hy'
    have e : D.deg P.tgt f.ker + D.deg Q.tgt f.im = D.d P.tgt :=
      h.tight.deg_ker_im.trans (d_eq _)
    rwa [sup_eq_left.mpr hy, ← e, add_right_comm, add_sub_cancel_right] at a

private theorem wit_comap (h : P.Tight Q f) (hy : y ≤ f.im) :
    P.Wit (f.comap y) ↔ Q.Wit y := by
  have e (hr : D.Reg Q.tgt y) :
      D.deg P.tgt (f.comap y) = D.deg P.tgt f.ker + D.deg Q.tgt y :=
    h.tight.deg_comap D.chart_law hr hy
  constructor
  · intro hx
    exact ⟨(price_comap h hy).mp (e ((h.tight.reg_comap_iff D.chart_law hy).mp hx.reg) ▸ hx.price)⟩
  · exact fun w => ⟨by rw [e w.reg, price_comap h hy]; exact w.price⟩

private theorem wit_map (h : P.Tight Q f) (m : f.Mono) (hx : x ≤ P.base.full) :
    Q.Wit (f.map x) ↔ P.Wit x := by
  rw [← wit_comap h (map_le_im ..), m.comap_map (by rw [h.on.src]; exact hx)]

private theorem le_im (h : P.Tight Q f) (e : f.Epi) (hy : y ≤ Q.base.full) : y ≤ f.im :=
  by rw [e.im,h.on.tgt]; exact hy

public theorem tight_wit_map_iff (h : P.Tight Q f) (m : f.Mono) (hx : x ≤ P.base.full) :
    Q.Wit (f.map x) ↔ P.Wit x := wit_map h m hx

public theorem tight_wit_comap_iff (h : P.Tight Q f) (e : f.Epi) (hy : y ≤ Q.base.full) :
    P.Wit (f.comap y) ↔ Q.Wit y := wit_comap h (le_im h e hy)

public theorem Tight.cancel_mono (hg : Q.Tight R g) (m : g.Mono)
    (on : f :ₒ P.base ⟶ Q.base) (h : P.Graph R (g ⊚ f)) : P.Graph Q f := by
  refine ⟨D.chart_integral.mp ((hg.tight.integral_post D.chart_law m on.tgt).mp h.ci), ?_⟩
  rw [← wit_map (Tight.plus (Tight.id P) hg) ((P.base.mono_id).plus m)
    (by rw [base_plus]; exact on.graph_le_full), ← hg.on.graph_comp_map on]
  exact h.wit

public theorem Tight.cancel_epi (hf : P.Tight Q f) (e : f.Epi)
    (on : g :ₒ Q.base ⟶ R.base) (h : P.Graph R (g ⊚ f)) : Q.Graph R g := by
  refine ⟨D.chart_integral.mp ((hf.tight.integral_pre D.chart_law e on.src).mp h.ci), ?_⟩
  have h' := Tight.plus hf (Tight.id R)
  rw [← wit_comap h' (le_im h' (e.plus R.base.epi_id)
    (by rw [base_plus]; exact on.graph_le_full)), ← on.graph_comp_comap hf.on]
  exact h.wit

public theorem Tight.ker (h : P.Tight Q f) : P.Wit f.ker := (wit_comap h bot_le).mpr (wit_bot _)

public theorem Tight.im (h : P.Tight Q f) : Q.Wit f.im :=
  by rw [← wit_comap h le_rfl, comap_im, h.on.src]; exact wit_full _

public theorem Tight.shift [Shifted L] (h : P.Tight Q f) (u) :
    (P.shift u).Tight (Q.shift u) f := by
  simpa only [base_line_pf, Ob.id_one, one_mul, Pack.shift] using
    Tight.mul (Tight.id (line F L u)) h

public theorem Tight.of_split_mono (hf : P.Graph Q f) (hg : Q.Graph P g)
    (h : g ⊚ f = P.base.id) :
    P.Tight Q f := ⟨hf, hf.ci.tight_section D.chart_law hg.ci h⟩

end Tight

public theorem Isom.id (P : Pack F L) : P.Isom P P.base.id :=
  ⟨.id _, P.base.iso_id⟩

private theorem of_chart (h : P.Graph Q f) (i : D.chart.Isom P.tgt Q.tgt f) :
    P.Isom Q f :=
  ⟨⟨h,i.toTight⟩, i.iso⟩

public theorem Isom.inv (h : P.Isom Q f) : Q.Isom P f.inv := by
  refine of_chart (h.toTight.cancel_mono h.iso.mono (by have := h.on; wt) ?_) (h.isom.inv D.chart_law)
  rw [h.iso.comp_inv,h.on.tgt]; exact .id _

private theorem of_match (h : P.Graph Q f) (m : D.chart.Match P.tgt Q.tgt f) : P.Isom Q f :=
  of_chart h (h.ci.isom D.chart_law m.iso (m.d_eq D.chart_law).le)

public theorem Isom.comp (hg : Q.Isom R g) (hf : P.Isom Q f) : P.Isom R (g ⊚ f) :=
  of_chart (hg.graph.comp hf.graph) (hg.isom.comp D.chart_law hf.isom)

public theorem Isom.plus (h : P.Isom Q f) (k : R.Isom S g) : (P + R).Isom (Q + S) (f ⊞ g) :=
  ⟨h.toTight.plus k.toTight, h.iso.plus k.iso⟩

public theorem Isom.mul (h : P.Isom Q f) (k : R.Isom S g) : (P * R).Isom (Q * S) (f * g) :=
  ⟨h.toTight.mul k.toTight, h.iso.mul k.iso⟩

public theorem Isom.shift [Shifted L] (h : P.Isom Q f) (u) : (P.shift u).Isom (Q.shift u) f :=
  ⟨h.toTight.shift u, h.iso⟩

public theorem Isom.of_le (h : P.Graph Q f) (i : f.Iso) (le : D.d Q.tgt ≤ D.d P.tgt) :
    P.Isom Q f := of_chart h (h.ci.isom D.chart_law i (by rwa [d_eq, d_eq]))

public theorem Isom.one : (1 : Pack F L).Isom 1 1 :=
  by simpa only [base_one, Ob.id_one] using Isom.id (1 : Pack F L)

public theorem Isom.swap (P Q : Pack F L) : (P * Q).Isom (Q * P) (P.base.swap Q.base) :=
  of_chart (Linkable.swap P Q).graph (D.chart_monoidal.swap P.bundle Q.bundle)

public theorem Isom.map_wit (h : P.Isom Q f) (hx : P.Wit x) : Q.Wit (f.map x) :=
  (wit_map h.toTight h.iso.mono hx.le).mpr hx

public theorem Isom.plusMul (P Q R : Pack F L) :
    ((P + Q) * R).Isom (P * R + Q * R) (P.base.plusMul Q.base R.base) :=
  of_match
    (((Graph.fst P Q).mul (.id R)).pair ((Graph.snd P Q).mul (.id R)))
    (D.chart_monoidal.plusMul P.bundle Q.bundle R.bundle)

public theorem Isom.mulPlus (P Q R : Pack F L) :
    (P * (Q + R)).Isom (P * Q + P * R) (P.base.mulPlus Q.base R.base) :=
  of_match
    (((Graph.id P).mul (.fst Q R)).pair ((Graph.id P).mul (.snd Q R)))
    (D.chart_monoidal.mulPlus P.bundle Q.bundle R.bundle)

section Same

public theorem Same.isom (h : P.Same Q) : P.Isom Q P.base.id :=
  .of_le h.graph (Ob.iso_id _) (by rw [h.eq])

public theorem Same.of_isom (h : P.Isom Q P.base.id) : P.Same Q :=
  ⟨D.chart_isom_eq h.isom,h.graph⟩

public theorem Same.symm (h : P.Same Q) : Q.Same P := by
  apply Same.of_isom
  have e : P.base.id.inv = P.base.id :=
    P.base.iso_id.inv_eq_of_left rfl (comp_id rfl)
  rw [← h.base,← e]
  exact (Same.isom h).inv

public theorem Same.mul (h : P.Same Q) (k : R.Same S) :
    (P*R).Same (Q*S) := by
  apply Same.of_isom
  rw [base_mul,Ob.id_mul]
  exact (Same.isom h).mul (Same.isom k)

public theorem Same.trans (h : P.Same Q) (k : Q.Same R) : P.Same R := by
  have i := (Same.isom k).comp (Same.isom h)
  rw [id_comp h.base] at i
  exact Same.of_isom i

public theorem Same.price (h : P.Same Q) (hx : P.Price x t) : Q.Price x t := by
  simpa only [Ob.map_id,inf_eq_left.mpr hx.host] using
    (Same.isom h).graph.price_map_of_mono hx (Same.isom h).iso.mono

public theorem Same.wit (h : P.Same Q) (hx : P.Wit x) : Q.Wit x := by
  simpa only [Ob.map_id, inf_eq_left.mpr hx.le] using (Same.isom h).map_wit hx

public theorem Same.graph_congr (h : P.Same R) (k : Q.Same S) (hf : P.Graph Q f) : R.Graph S f := by
  have i := (k.graph.comp hf).comp (Same.symm h).graph
  rwa [id_comp hf.on.tgt, comp_id (hf.on.src.trans h.base)] at i

public theorem Same.tight_congr (h : P.Same R) (k : Q.Same S) (hf : P.Tight Q f) : R.Tight S f :=
  ⟨Same.graph_congr h k hf.graph, by rw [← h.eq, ← k.eq]; exact hf.tight⟩

public theorem Same.refl (P : Pack F L) : P.Same P := ⟨rfl, .id _⟩

private theorem same_move [Shifted L] (u) (P : Pack F L) :
    (line F L u * P).Same (P * line F L u) := by
  apply Same.of_isom
  simpa only [base_mul,base_line_pf,one_mul,Ob.swap_one_left] using Isom.swap (line F L u) P

public theorem Same.of_graph (h : P.Graph Q P.base.id) (k : Q.Graph P P.base.id) : P.Same Q :=
  Same.of_isom ⟨.of_split_mono h k (id_comp rfl), Ob.iso_id _⟩

public theorem Same.price_iff (h : P.Same Q) : (P.Price x t ↔ Q.Price x t) :=
  ⟨Same.price h, Same.price (Same.symm h)⟩

public theorem Same.wit_iff (h : P.Same Q) : (P.Wit x ↔ Q.Wit x) :=
  ⟨Same.wit h, Same.wit (Same.symm h)⟩

public theorem Same.plus (h : P.Same Q) (k : R.Same S) : (P + R).Same (Q + S) := by
  apply Same.of_isom
  rw [base_plus, ← id_plus_id]
  exact (Same.isom h).plus (Same.isom k)

public theorem Same.shift [Shifted L] (h : P.Same Q) (u) : (P.shift u).Same (Q.shift u) :=
  Same.mul (Same.refl _) h

public theorem Same.shift_mul [Shifted L] (P Q : Pack F L) (u v) :
    ((P * Q).shift (u + v)).Same (P.shift u * Q.shift v) := by
  simpa only [Pack.shift, line_add_pf, mul_assoc] using
    Same.mul (Same.refl (line F L u)) (Same.mul (same_move v P) (Same.refl Q))

public theorem Same.shift_plus [Shifted L] (P Q : Pack F L) (u) :
    ((P + Q).shift u).Same (P.shift u + Q.shift u) := by
  apply Same.of_isom
  simpa only [Pack.shift, base_mul, base_line_pf, base_plus, one_mul, Ob.one_mulPlus] using
    Isom.mulPlus (line F L u) P Q

public theorem Same.isom_congr (h : P.Same R) (k : Q.Same S) (hf : P.Isom Q f) : R.Isom S f :=
  ⟨Same.tight_congr h k hf.toTight, hf.iso⟩

end Same

end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
