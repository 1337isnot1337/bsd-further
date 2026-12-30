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

omit [H.PP] [K.PP] in
private lemma over_eq_of_id {P Q : Presentation j} {b c} (e : P.obj = Q.obj)
    (hb : Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) b)
    (hc : Over (H.slice Q.toSlice) (K.slice Q.toSlice) (a Q.X) c)
    (eq : K.arr Q.obj.id ⊚ b = c ⊚ H.arr Q.obj.id) : b = c := by
  have t : b.tgt = K.ob Q.obj := hb.obj.tgt.trans (congrArg K.ob e)
  rw [K.arr_idT, H.arr_idT, id_comp t, comp_id (show c.src = H.ob Q.obj from hc.obj.src)] at eq
  exact eq

include on nat cuts in
lemma extend_of [D.Reg] [j.Spans] :
    ∃ η : H.Trans K, (∀ X, j.Dom X → η.app (j.ob X) = a X) ∧
      ∀ Y, ∃ P : Presentation j, P.obj = Y ∧
        Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) (η.app Y) := by
  obtain ⟨b, agree, natural, -⟩ := descendLift
    (fun P : Presentation j => P.obj) Ob.id
    (fun X Y f => f :ₒ X ⟶ Y) Presentation.Induced
    (fun P g => Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) g)
    (fun f g k => K.arr f ⊚ g = k ⊚ H.arr f)
    (Presentation.exists_obj j) (fun X => on_self X.id)
    (fun _ _ _ hf => Presentation.fork hf) (atPresentation on cuts)
    (fun _ _ _ _ _ hf hb hc => natural_induced nat hf hb hc)
    (fun _ _ _ _ => over_eq_of_id)
  have atObject (Y : D.Ob) : ∃ P : Presentation j, P.obj = Y ∧
      Over (H.slice P.toSlice) (K.slice P.toSlice) (a P.X) (b Y) := by
    obtain ⟨P, rfl⟩ := Presentation.exists_obj j Y
    exact ⟨P, rfl, (agree P _).mpr rfl⟩
  let η : H.Trans K := {
    dom := fun _ => K.dom_all _
    app := b
    on := by
      intro Y
      obtain ⟨P, rfl, hb⟩ := atObject Y
      exact hb.obj
    natural' := fun f _ _ => natural _ _ f f.on_self }
  refine ⟨η, fun X d => ?_, atObject⟩
  have ax : Over (H.slice (Presentation.gen d).toSlice) (K.slice (Presentation.gen d).toSlice)
      (a (Presentation.gen d).X) (a X) := by
    change Over (H.slice (j.ob X).whole) (K.slice (j.ob X).whole) (a X) (a X)
    rw [H.slice_whole (H.dom_all _), K.slice_whole (K.dom_all _)]
    exact over_whole (on _ d)
  exact ((agree (Presentation.gen d) _).mp ax).symm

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
