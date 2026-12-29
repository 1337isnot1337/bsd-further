/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Map

/-!
# Presentations over generators

A presentation is a slice with specified host over a generator.
Two presentations and any arrow between their quotient objects
refine into a fork: a third presentation for the source from which
the identity and that arrow are both induced by host maps on generators.
The descent argument uses only this fork and the behavior of lifts on
its two legs. It also applies when presentations and arrows are pairs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

section Descent

variable {P : Type*} {X : Type*} {A : Type*} {B : Type*} (π : P → X) (i : X → A)
    (T : X → X → A → Prop) (I : P → P → A → Prop)
    (L : P → B → Prop) (N : A → B → B → Prop)
    (cover : Function.Surjective π) (unit : ∀ x, T x x (i x))
    (fork : ∀ p q f, T (π p) (π q) f →
      ∃ r, π r = π p ∧ I r p (i (π p)) ∧ I r q f)
    (lift : ∀ p, ∃ b, L p b)
    (ind : ∀ p q f b c, I p q f → L p b → L q c → N f b c)
    (sep : ∀ p q b c, π p = π q → L p b → L q c → N (i (π q)) b c → b = c)

include fork lift ind sep

/-- For an arrow between presented objects, the identity leg identifies the
refined lift with the source lift. The other leg then gives naturality.
Neither coverage of all objects nor admissibility of all identities is needed. -/
theorem naturalOfFork {p q : P} {f : A} {b c : B}
    (hf : T (π p) (π q) f) (hb : L p b) (hc : L q c) : N f b c := by
  obtain ⟨r, e, left, right⟩ := fork p q f hf
  obtain ⟨d, hd⟩ := lift r
  have eq : d = b := sep r p d b e hd hb (ind r p _ d b left hd hb)
  exact eq ▸ ind r q f d c right hd hc

include cover unit in
/-- If presentations cover the objects and identities are admissible, the lifts
are exactly the values of a unique family natural on every admissible arrow. -/
theorem descendLift :
    ∃ u : X → B, (∀ p b, L p b ↔ b = u (π p)) ∧
      (∀ x y f, T x y f → N f (u x) (u y)) ∧
      ∀ v : X → B, (∀ p, L p (v (π p))) → v = u := by
  have localNat {p q : P} {f b c} (hf : T (π p) (π q) f) (hb : L p b) (hc : L q c) :=
    naturalOfFork π i T I L N fork lift ind sep hf hb hc
  choose rep obj using fun x => cover x
  choose u hu using fun x => lift (rep x)
  -- Compare any lift with the chosen representative over the same object.
  have agree (p : P) (b : B) (hb : L p b) : b = u (π p) := by
    have h : T (π (rep (π p))) (π p) (i (π p)) := by
      rw [obj]
      exact unit _
    exact (sep _ _ _ _ (obj (π p)) (hu _) hb (localNat h (hu _) hb)).symm
  have realizes (p : P) : L p (u (π p)) := by
    obtain ⟨b, hb⟩ := lift p
    exact agree p b hb ▸ hb
  refine ⟨u, ?_, ?_, ?_⟩
  · intro p b
    exact ⟨agree p b, fun e => e.symm ▸ realizes p⟩
  · intro x y f hf
    obtain ⟨p, rfl⟩ := cover x
    obtain ⟨q, rfl⟩ := cover y
    exact localNat hf (realizes p) (realizes q)
  · intro v hv
    funext x
    obtain ⟨p, rfl⟩ := cover x
    exact agree p _ (hv p)

end Descent

open Ob Arr

open Slice
variable {C D E : Sheet}

structure Presentation (j : C.Map D) extends Slice D where
  X : C.Ob
  dom : j.Dom X
  host_eq : host = j.ob X
  valid : toSlice.Valid

namespace Presentation

variable {j : C.Map D}

/-- Trivial presentation. -/
def gen {X} (d : j.Dom X) : Presentation j :=
  ⟨(j.ob X).whole, X, d, rfl, valid_whole _⟩

lemma exists_obj (j : C.Map D) [j.Spans] (A : D.Ob) :
    ∃ P : Presentation j, P.obj = A := by
  obtain ⟨X,d,U,i,p,hi,mi,hp,ep⟩ := j.presents A
  let s : D.Slice := {host := j.ob X, mid := U, obj := A, i := i, p := p}
  exact ⟨⟨s, X, d, rfl, hi, hp, mi, ep⟩, rfl⟩

/-- A map induced by a generator arrow. -/
def Induced (P Q : Presentation j) (f : D.Arr) : Prop :=
  ∃ a, (a :ₒ P.X ⟶ Q.X) ∧ Over P.toSlice Q.toSlice (j.arr a) f

private lemma slice_fork [D.Reg] {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    {f} (hf : f :ₒ s.obj ⟶ t.obj) :
    ∃ u, Over u s (s.host.fst t.host) s.obj.id ∧ Over u t (s.host.snd t.host) f := by
  let i := s.obj.id.pair f
  have hi : i :ₒ s.obj ⟶ s.obj ⊞ t.obj := On.pair (on_self _) hf
  let g : D.Slice := { host := s.obj ⊞ t.obj, obj := s.obj, mid := s.obj, i := i, p := s.obj.id }
  have hg : g.Valid := ⟨hi, on_self _, (mono_id _).pair_left f, epi_id _⟩
  have fl := (hs.plus ht).flatten hg rfl
  refine ⟨_, fl.over hs.flatten_whole (hs.over_fst ht) ?_,
    fl.over ht.flatten_whole (hs.over_snd ht) ?_⟩
  · refine ⟨hg, valid_whole _, on_self _, on_self _, s.obj.id, on_self _, ?_, rfl⟩
    exact (fst_comp_pair (tgt_id _) hf.tgt).trans (id_comp (tgt_id _)).symm
  · refine ⟨hg, valid_whole _, on_self _, hf, f, hf, ?_, ?_⟩
    · exact (snd_comp_pair (tgt_id _) hf.tgt hf.src.symm).trans (id_comp hf.tgt).symm
    · exact (comp_id hf.src).trans (id_comp hf.tgt).symm

lemma on_inv {r : D.Arr} {A B} (h : r :ₒ A ⟶ B) : r.inv :ₒ B ⟶ A := by
  simp [h.src, h.tgt]

private lemma rehost {u : D.Slice} (hu : u.Valid)
    {X} (d : j.Dom X) {r} (hr : r :ₒ j.ob X ⟶ u.host) (ir : r.Iso) :
    ∃ P : Presentation j, P.X = X ∧ Over P.toSlice u r u.obj.id := by
  let v : D.Slice := {u with host := j.ob X, i := r.inv ⊚ u.i}
  have k := on_inv hr
  have hv : v.Valid := ⟨k.comp hu.i, hu.p,
    ir.inv.mono.comp hu.mono (hu.i.tgt.trans k.src.symm), hu.epi⟩
  refine ⟨⟨v,X,d,rfl,hv⟩, rfl, hv, hu, hr, on_self _, u.mid.id, on_self _, ?_, ?_⟩
  · change r ⊚ (r.inv ⊚ u.i) = u.i ⊚ _
    rw [← comp_assoc, ir.comp_inv, hr.tgt, id_comp hu.i.tgt, comp_id hu.i.src]
  · exact (id_comp hu.p.tgt).trans (comp_id hu.p.src).symm

lemma fork [D.Reg] {P Q : Presentation j} {f} (hf : f :ₒ P.obj ⟶ Q.obj) :
    ∃ R : Presentation j, R.obj = P.obj ∧ R.Induced P P.obj.id ∧ R.Induced Q f := by
  obtain ⟨u,h,k⟩ := slice_fork P.valid Q.valid hf
  rw [P.host_eq, Q.host_eq] at h k
  have e : j.ob P.X ⊞ j.ob Q.X = u.host := h.arr.src
  have hr : j.addator P.X Q.X :ₒ j.ob (P.X ⊞ Q.X) ⟶ u.host :=
    ⟨j.src_addator .., (j.tgt_addator ..).trans e⟩
  obtain ⟨R,eq,t⟩ := rehost h.src (j.dom_plus P.dom Q.dom) hr (j.iso_addator P.dom Q.dom)
  have h' := h.comp t
  have k' := k.comp t
  rw [j.fst_addator, comp_id h.obj.src] at h'
  rw [j.snd_addator, comp_id k.obj.src] at k'
  exact ⟨R, h'.obj.src.symm, ⟨_, ⟨eq.symm,rfl⟩, h'⟩, ⟨_, ⟨eq.symm,rfl⟩, k'⟩⟩

end Presentation

/-- A slice arrow lifting an isomorphism compatible with interval endpoints. -/
lemma over_iso {s t : D.Slice} (hs : s.Valid) (ht : t.Valid)
    {f} (hf : f :ₒ s.host ⟶ t.host) (i : f.Iso)
    (lo : f.map s.lo = t.lo) (hi : f.map s.hi = t.hi) :
    ∃ g, Over s t f g ∧ g.Iso :=
  let h := Span.over ⟨hs,ht,hf,lo.le,hi.le⟩
  ⟨_, h, h.iso i.mono lo hi⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
