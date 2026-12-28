/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Fork
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

/-!
# Natural transformations and extension
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr Slice

variable {C D E : Sheet} {j : C.Map D}
variable {H K : D.Map E} [H.Total] [K.Total] [H.PP] [K.PP]

lemma trans_over (η : H.Trans K) {s : D.Slice} (hs : s.Valid) :
    Over (H.slice s) (K.slice s) (η.app s.host) (η.app s.obj) := by
  refine ⟨hs.map H, hs.map K, η.on _, η.on _, η.app s.mid, η.on _, ?_, ?_⟩
  · have e := η.natural' s.i (H.dom_all _) (H.dom_all _)
    rw [hs.i.src, hs.i.tgt] at e
    exact e.symm
  · have e := η.natural' s.p (H.dom_all _) (H.dom_all _)
    rw [hs.p.src, hs.p.tgt] at e
    exact e.symm

lemma trans_ext (j : C.Map D) [j.Spans] {η θ : H.Trans K}
    (h : ∀ X, j.Dom X → η.app (j.ob X) = θ.app (j.ob X)) : η = θ := by
  have e : η.app = θ.app := by
    funext Y
    obtain ⟨P,rfl⟩ := Presentation.exists_obj j Y
    have he : η.app P.host = θ.app P.host := by rw [P.host_eq, h _ P.dom]
    exact (trans_over η P.valid).unique (he ▸ trans_over θ P.valid)
  cases η
  cases θ
  cases e
  rfl

section
variable {a : C.Ob → E.Arr}
variable (on : ∀ X, j.Dom X → (a X :ₒ H.ob (j.ob X) ⟶ K.ob (j.ob X)))
variable (nat : ∀ f : C.Arr, j.Dom f.src → j.Dom f.tgt →
    K.arr (j.arr f) ⊚ a f.src = a f.tgt ⊚ H.arr (j.arr f))
variable (cuts : ∀ X, j.Dom X → ∀ U, U ≤ (j.ob X).full →
    (a X).map (H.cut U) ≤ K.cut U)

include on cuts in
private lemma atPresentation (P : Presentation j) :
    ∃ g, Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) g := by
  refine Span.exists_over ⟨P.valid.map H, P.valid.map K, ?_, ?_, ?_⟩
  · rw [H.host_slice, K.host_slice, P.host_eq]
    exact on _ P.dom
  · rw [P.valid.lo_map H, P.valid.lo_map K]
    exact cuts _ P.dom _ (P.host_eq ▸ P.valid.lo_le)
  · rw [P.valid.hi_map H, P.valid.hi_map K]
    exact cuts _ P.dom _ (P.host_eq ▸ P.valid.hi_le)

include nat in
private lemma natural_induced {P Q : Presentation j} {f} (hf : P.Induced Q f) {b c}
    (hb : Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) b)
    (hc : Over (H.slice Q.toSlice) (K.slice Q.toSlice) (a Q.X) c) :
    K.arr f ⊚ b = c ⊚ H.arr f := by
  obtain ⟨u,hu,o⟩ := hf
  have e := nat u (hu.src ▸ P.dom) (hu.tgt ▸ Q.dom)
  rw [hu.src, hu.tgt] at e
  have lhs := (o.map K).comp hb
  rw [e] at lhs
  exact lhs.unique (hc.comp (o.map H))

include on nat cuts

private lemma natural_local [D.Reg] {P Q : Presentation j} {f} (hf : f :ₒ P.obj ⟶ Q.obj)
    {b c} (hb : Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) b)
    (hc : Over (H.slice Q.toSlice) (K.slice Q.toSlice) (a Q.X) c) :
    K.arr f ⊚ b = c ⊚ H.arr f := by
  obtain ⟨R,e,l,r⟩ := Presentation.fork hf
  obtain ⟨g,hg⟩ := atPresentation on cuts R
  have t : g.tgt = K.ob P.obj := hg.obj.tgt.trans (congrArg K.ob e)
  have eq := natural_induced nat l hg hb
  rw [H.arr_idT, K.arr_idT, id_comp t, comp_id (show b.src = H.ob P.obj from hb.obj.src)] at eq
  exact eq ▸ natural_induced nat r hg hc

lemma extend_of [D.Reg] [j.Spans] :
    ∃ η : H.Trans K, (∀ X, j.Dom X → η.app (j.ob X) = a X) ∧
      ∀ Y, ∃ P : Presentation j, P.obj = Y ∧
        Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) (η.app Y) := by
  choose P ep using Presentation.exists_obj j
  choose b hb using fun Y => atPresentation on cuts (P Y)
  have on' (Y) : b Y :ₒ H.ob Y ⟶ K.ob Y := by
    have e := (hb Y).obj
    rw [H.obj_slice, K.obj_slice, ep] at e
    exact e
  let η : H.Trans K := {
    dom := fun _ => K.dom_all _
    app := b
    on := on'
    natural' := fun f _ _ =>
      natural_local on nat cuts ⟨(ep _).symm,(ep _).symm⟩ (hb f.src) (hb f.tgt) }
  refine ⟨η, fun X d => ?_, fun Y => ⟨P Y, ep Y, hb Y⟩⟩
  have ax : Over (H.slice (Presentation.gen d).toSlice) (K.slice (Presentation.gen d).toSlice)
      (a (Presentation.gen d).X) (a X) := by
    change Over (H.slice (j.ob X).whole) (K.slice (j.ob X).whole) (a X) (a X)
    rw [H.slice_whole (H.dom_all _), K.slice_whole (K.dom_all _)]
    exact over_whole (on _ d)
  have eq := natural_local on nat cuts (f := (j.ob X).id) ⟨(ep _).symm,rfl⟩ (hb (j.ob X)) ax
  rw [K.arr_idT, H.arr_idT, id_comp (on' _).tgt, comp_id (on _ d).src] at eq
  exact eq

end

variable {a : C.Ob → E.Arr} (h : j.GeneratorIso H K a)
include h

lemma extend_iso [D.Reg] [j.Spans] :
    ∃ η : H.Trans K, η.IsIso ∧ ∀ X, j.Dom X → η.app (j.ob X) = a X := by
  obtain ⟨η, eq, ov⟩ := extend_of h.on h.natural fun X d U hu => (h.cuts X d U hu).le
  refine ⟨η, fun Y _ => ?_, eq⟩
  obtain ⟨P, -, o⟩ := ov Y
  exact o.iso (h.iso _ P.dom).mono
    (by rw [P.valid.lo_map H, P.valid.lo_map K]; exact h.cuts _ P.dom _ (P.host_eq ▸ P.valid.lo_le))
    (by rw [P.valid.hi_map H, P.valid.hi_map K]; exact h.cuts _ P.dom _ (P.host_eq ▸ P.valid.hi_le))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
