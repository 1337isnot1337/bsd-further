/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Existence
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Extend
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.ExtendSym
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Quasi

/-!
# Extension up to isomorphism

In `Abel.extendUpToIso`, the total monoidal abelization `j` need not
be injective on objects. Under the rectangle and flatness hypotheses
of the theorem, we first extend `j` and `F` strictly along the canonical abelization,
which is injective on objects. The extension of `j` is an equivalence.
To compare cuts, pull them back to a generator along a presentation.
To lift an object, realize the same interval on both sides.
Composing the other extension with the quasi-inverse gives the desired
extension up to a monoidal isomorphism respecting cuts.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open Arr Ob

variable {B C D E : Sheet}

namespace ExtendsAlong

open Abel

variable {H : D.Map E} [H.Total] [H.PP] {j : C.Map D} [j.PP]
  {F : C.Map E} [F.PP]

theorem reflects [j.Spans] [j.CutSurj] [F.Reflects]
    (h : H.ExtendsAlong j F) : H.Reflects where
  le_of {A} _ {U V} hu hv e := by
    obtain ⟨P, rfl⟩ := Presentation.exists_obj j A
    -- Pullback detects order and commutes with H.
    have le := (H.slice P.toSlice).pull_mono e
    rw [P.valid.pull_map H hu, P.valid.pull_map H hv] at le
    apply (P.valid.pull_le_pull_iff hu).mp
    obtain ⟨S, hs, es⟩ := j.cut_surj P.dom (W := P.pull U) (P.host_eq ▸ P.valid.pull_le U)
    obtain ⟨T, ht, et⟩ := j.cut_surj P.dom (W := P.pull V) (P.host_eq ▸ P.valid.pull_le V)
    rw [← es, ← et, h.cut _ P.dom _ hs, h.cut _ P.dom _ ht] at le
    rw [← es, ← et]
    exact j.cut_mono ((F.cut_le_cut (h.dom P.dom) hs ht).mp le)

theorem cutSurj [j.Spans] [F.CutSurj]
    (h : H.ExtendsAlong j F) : H.CutSurj where
  cut_surj A _ V hv := by
    obtain ⟨P, rfl⟩ := Presentation.exists_obj j A
    -- Lift the pullback on the generator, then push it down the original slice.
    have bound := (P.valid.map H).pull_le V
    rw [H.host_slice, P.host_eq, h.ob _ P.dom] at bound
    obtain ⟨U, hu, eq⟩ := F.cut_surj (h.dom P.dom) bound
    have le : j.cut U ≤ P.host.full := P.host_eq ▸ j.cut_le_full P.dom hu
    refine ⟨P.push (j.cut U), P.valid.push_le _, ?_⟩
    rw [← P.valid.push_map H le, h.cut _ P.dom _ hu, eq, (P.valid.map H).push_pull hv]

theorem isEquiv [D.Ab] [j.Total] [j.Spans] [j.CutSurj] [F.Embeds] [F.Spans]
    (h : H.ExtendsAlong j F) : H.IsEquiv where
  toCutSurj := h.cutSurj
  toReflects := h.reflects
  ess_surj Y := by
    obtain ⟨I, B, rfl⟩ := has_window F Y
    let A : Window j I := .canon (j.dom_all _)
    -- H sends the host and both endpoints of A to those of B.
    obtain ⟨g, hg, iso⟩ := (A.valid.map H).exists_over_iso B.valid
      (by rw [H.host_slice, A.eq_host, h.ob _ A.dom, B.eq_host])
      (by rw [A.valid.lo_map H, A.eq_lo, h.cut _ A.dom _ I.low, B.eq_lo])
      (by rw [A.valid.hi_map H, A.eq_hi, h.cut _ A.dom _ I.bound, B.eq_hi])
    exact ⟨⟨A.obj, B.obj, H.dom_all _, g, hg.obj, iso⟩, rfl⟩

end ExtendsAlong

section Sim

variable [B.Tensor] [C.Tensor] [D.Tensor] [E.Tensor]

/-- Existence of a monoidal isomorphism respecting cuts (target functor
may have larger domain). -/
@[expose] def IsoCompatible (F G : C.Map D) [F.PP] [F.Sym] [G.PP] [G.Sym] : Prop :=
  ∃ η : F.Trans G, η.IsIso ∧ η.Monoidal ∧ η.Respects

namespace IsoCompatible

variable {F G H : C.Map D} [F.PP] [F.Sym] [G.PP] [G.Sym] [H.PP] [H.Sym]

theorem trans : F.IsoCompatible G → G.IsoCompatible H → F.IsoCompatible H := by
  rintro ⟨η,i,m,r⟩ ⟨θ,j,n,s⟩
  exact ⟨θ.comp η, j.comp i,n.comp m,s.comp r⟩

theorem symm [F.Total] : F.IsoCompatible G → G.IsoCompatible F := by
  rintro ⟨η,i,m,r⟩
  exact ⟨η.inv i (fun _ _ => by wt), Trans.isIso_inv i _,m.inv i _,r.inv i _⟩

theorem pre (K : B.Map C) [K.PP] [K.Sym] :
    F.IsoCompatible G → (F.comp K).IsoCompatible (G.comp K) := by
  rintro ⟨η,i,m,r⟩
  exact ⟨η.pre K,i.pre K,m.pre K,r.pre K⟩

theorem post (K : D.Map E) [K.PP] [K.Sym] :
    F.IsoCompatible G → (K.comp F).IsoCompatible (K.comp G) := by
  rintro ⟨η,i,m,r⟩
  exact ⟨η.post K (i.postDom K),i.post _ _,m.post _ _,r.post _ _⟩

theorem of_matches
    (dom : ∀ X, F.Dom X → G.Dom X)
    (ob : ∀ X, F.Dom X → F.ob X = G.ob X)
    (arr : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt → F.arr f = G.arr f)
    (cut : ∀ X, F.Dom X → ∀ U, U ≤ X.full → F.cut U = G.cut U)
    (unit : F.unit = G.unit)
    (split : ∀ X Y, F.Dom X → F.Dom Y → F.split X Y = G.split X Y) :
    F.IsoCompatible G := by
  have i := Trans.isId_ofEq dom ob arr
  exact ⟨_,i.isIso,i.monoidal unit split,i.respects cut⟩

theorem assoc (K : D.Map E) (G : C.Map D) (F : B.Map C)
    [K.PP] [K.Sym] [G.PP] [G.Sym] [F.PP] [F.Sym] :
    ((K.comp G).comp F).IsoCompatible (K.comp (G.comp F)) :=
  of_matches (fun _ => (assoc_dom K G F _).mp)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (assoc_unit ..) (fun _ _ => assoc_split K G F)

theorem id_comp (F : C.Map D) [F.PP] [F.Sym] :
    (D.idMap.comp F).IsoCompatible F :=
  of_matches (fun _ h => h.1)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (inclusion_comp_unit _ F) (fun _ _ _ _ => inclusion_comp_split _ F _ _)

end IsoCompatible

theorem ExtendsAlong.isoCompatible
    {H : D.Map E} [H.PP] [H.Sym] {j : C.Map D} [j.PP] [j.Sym]
    {F : C.Map E} [F.PP] [F.Sym] (h : H.ExtendsAlong j F) (s : H.ExtendsSymAlong j F) :
    (H.comp j).IsoCompatible F :=
  .of_matches (fun _ d => h.dom d.1) (fun _ d => h.ob _ d.1)
    (fun _ d e => h.arr _ d.1 e.1) (fun _ d => h.cut _ d.1) s.unit
    (fun _ _ d e => s.split _ _ d.1 e.1)

theorem IsoCompatible.quasi_comp {G : B.Map D} [G.Total] [G.PP] [G.Sym] [G.IsEquiv]
    {i : C.Map B} [i.Total] [i.PP] [i.Sym]
    {j : C.Map D} [j.PP] [j.Sym] (h : (G.comp i).IsoCompatible j) :
    (G.quasi.comp j).IsoCompatible i := by
  have q : (G.quasi.comp G).IsoCompatible B.idMap :=
    ⟨G.quasiSource,G.isIso_quasiSource,G.monoidal_quasiSource,G.respects_quasiSource⟩
  exact (h.symm.post G.quasi).trans <|
    (assoc G.quasi G i).symm.trans <| (q.pre i).trans (id_comp i)

end Sim

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

/-- Universal property without object-injectivity hypothesis, for
total monoidal abelizations. -/
theorem extendUpToIso {C D E : Sheet}
    [C.Tensor] [C.Rectangle] [C.FlatRects]
    [D.Ab] [D.Tensor] [D.Rectangle] [D.RightExact]
    [E.Ab] [E.Tensor] [E.Rectangle] [E.RightExact]
    (j : C.Map D) [j.Total] [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect] [j.FlatImage]
    (F : C.Map E) [F.Total] [F.PP] [F.Sym] [F.Rect] [F.FlatImage] :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.PP) (_ : H.Sym) (η : (H.comp j).Trans F),
      η.IsIso ∧ η.Monoidal ∧ η.Respects := by
  obtain ⟨B,_,_,_,_,i,_,_,_,_,_,_,_,_,_,inj,_⟩ := tensor C
  obtain ⟨G,_,_,g⟩ := extend i j inj.injOn (by intros; wt)
  obtain ⟨K,_,_,k⟩ := extend i F inj.injOn (by intros; wt)
  obtain ⟨_,gs⟩ := extend_sym g
  obtain ⟨_,ks⟩ := extend_sym k
  have := g.isEquiv
  refine ⟨K.comp G.quasi,inferInstance,inferInstance,inferInstance,?_⟩
  exact (Map.IsoCompatible.assoc K G.quasi j).trans <|
    ((g.isoCompatible gs).quasi_comp.post K).trans (k.isoCompatible ks)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
