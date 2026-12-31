/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Seed
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedPlus
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Filter.Basic

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Filter

universe u v w
namespace Seed

variable
  {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w} [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

structure Probe (s : Seed P Cut) where
  X : O
  c : Cut X

variable (s : Seed P Cut)

structure Edge (j k : s.Probe) where
  p : Hom k.X j.X
  hit : s.map p k.c = j.c

inductive Path : s.Probe → Type (max u v w)
  | root (j) : Path j
  | step {j k} (p : Path j) (e : s.Edge j k) : Path k

structure Node where
  j : s.Probe
  p : s.Path j

namespace Node

variable {s}

abbrev child (a : s.Node) {k} (e : s.Edge a.j k) : s.Node := ⟨_, a.p.step e⟩

def Next (a b : s.Node) : Prop := ∃ k, ∃ e : s.Edge a.j k, b = a.child e

instance : Preorder s.Node where
  le := Relation.ReflTransGen Next
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem le_child (a : s.Node) {k} (e : s.Edge a.j k) : a ≤ a.child e :=
  Relation.ReflTransGen.single ⟨_, e, rfl⟩

theorem induction
    {a : s.Node} {P : s.Node → Prop}
    (ha : P a) (step : ∀ b ≥ a, P b → ∀ k (e : s.Edge b.j k), P (b.child e))
    : ∀ b ≥ a, P b := by
  intro b h
  change Relation.ReflTransGen Next a b at h
  induction h with
  | refl => exact ha
  | tail h g ih =>
    obtain ⟨k, e, rfl⟩ := g
    exact step _ h ih k e

end Node

def denseFilter : Filter s.Node where
  sets := {u | ∀ a, ∃ b ≥ a, ∀ c ≥ b, c ∈ u}
  univ_sets _ := ⟨_, le_rfl, fun _ _ => trivial⟩
  sets_of_superset h h' a :=
    let ⟨b, hb, j⟩ := h a
    ⟨b, hb, fun c hc => h' (j c hc)⟩
  inter_sets h h' a :=
    let ⟨b, hb, j⟩ := h a
    let ⟨d, hd, j'⟩ := h' b
    ⟨d, hb.trans hd, fun c hc => ⟨j c (hd.trans hc), j' c hc⟩⟩

theorem eventually_denseFilter {p : s.Node → Prop}
    : (∀ᶠ a in s.denseFilter, p a) ↔ ∀ a, ∃ b ≥ a, ∀ c ≥ b, p c :=
  Iff.rfl

/-- Raw data at a node. -/
abbrev DataAt (X : O) (a : s.Node) := Hom a.j.X X

/-- Compatibility at a node (all immediate extensions pull back). -/
def Compat {X : O} (x : ∀ a, s.DataAt X a) (a : s.Node) : Prop :=
  ∀ (k) (e : s.Edge a.j k), x (a.child e) = P.comp (x a) e.p

abbrev restrictData {X : O} {a : s.Node} (v : s.DataAt X a) {k} (e : s.Edge a.j k)
    : s.DataAt X (a.child e) :=
  P.comp v e.p

variable {A B : O}

/-- Compatible germs before quotienting. -/
def sec (A) : AddSubgroup ((a : s.Node) → s.DataAt A a) where
  carrier := {x | ∀ᶠ a in s.denseFilter, s.Compat x a}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall (fun _ _ _ => (P.zero_comp _ _).symm)
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    refine (hx.and hy).mono ?_
    rintro a ⟨ha, hb⟩ k e
    rw [Pi.add_apply, Pi.add_apply, ha, hb, P.add_comp]
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at *
    refine hx.mono ?_
    intro a ha k e
    rw [Pi.neg_apply, Pi.neg_apply, ha, P.neg_comp]

theorem ever (x : s.sec A) : ∀ᶠ a in s.denseFilter, s.Compat x.1 a := x.2

/--
If a condition on sections can locally be achieved and eventually
persists by restriction, patch solutions into a section which
eventually solves the problem.
-/
theorem patch {X : O} (Q : ∀ a, s.DataAt X a → Prop)
    (exists_loc : ∀ a, ∃ b ≥ a, ∃ v, Q b v)
    (persists : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
      ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e)) :
    ∃ x : s.sec X, ∀ᶠ a in s.denseFilter, Q a (x.1 a) := by
  classical
  -- First find a cone of solvable nodes above each node.
  have solvable : ∀ᶠ a in s.denseFilter, ∃ v, Q a v := by
    refine s.eventually_denseFilter.mpr fun a => ?_
    obtain ⟨b, hab, h⟩ := s.eventually_denseFilter.mp persists a
    obtain ⟨c, hbc, sol⟩ := exists_loc b
    refine ⟨c, hab.trans hbc, Node.induction sol ?_⟩
    rintro d hd ⟨v, hv⟩ k e
    exact ⟨_, h d (hbc.trans hd) v hv k e⟩
  -- Keep the restriction of the parent whenever it solves Q at the child.
  let pick (a : s.Node) (v : s.DataAt X a) := if Q a v then v else Classical.epsilon (Q a)
  let inherited (a : s.Node) : s.DataAt X a :=
    Path.rec (motive := fun j _ => Hom j.X X) (fun _ => 0)
      (fun p e v => P.comp (pick ⟨_, p⟩ v) e.p) a.p
  let x (a : s.Node) := pick a (inherited a)
  have solves : ∀ᶠ a in s.denseFilter, Q a (x a) := by
    refine solvable.mono fun a ha => ?_
    unfold x pick
    split
    · assumption
    · exact Classical.epsilon_spec ha
  refine ⟨⟨x, ?_⟩, solves⟩
  refine (solves.and persists).mono ?_
  rintro a ⟨ha, h⟩ k e
  change pick (a.child e) (s.restrictData (x a) e) = _
  exact ite_eq_left (h _ ha k e)

def secAct (f : Hom A B) : s.sec A →+ s.sec B :=
  AddMonoidHom.mk'
    (fun x => ⟨
      fun a => P.comp f (x.1 a),
      (show (∀ᶠ a in s.denseFilter, s.Compat _ a) from
        (s.ever x).mono (by intro a hx k e; dsimp; rw [hx, P.comp_assoc]))
    ⟩)
    (fun _ _ => Subtype.ext (funext (fun _ => P.comp_add ..)))

/-- Sections contained in a cut. -/
def secCut (u : Cut A) : AddSubgroup (s.sec A) where
  carrier := {x | ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    exact (hx.and hy).mono (fun _ h => (s.map_add _ _ _).trans (sup_le h.1 h.2))
  neg_mem' {x} hx := by simpa using hx

theorem secCut_mem (u : Cut A) (x : s.sec A)
    : x ∈ s.secCut u ↔ ∀ᶠ a in s.denseFilter, s.map (x.1 a) a.j.c ≤ u :=
  Iff.rfl

theorem secCut_mono : Monotone (s.secCut (A := A)) := by
  intro _ _ h _ hx
  exact (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 hx).mono (fun _ hx => hx.trans h))

theorem secCut_act (f : Hom A B) (u : Cut A) (x : s.sec A) (h : x ∈ s.secCut u)
    : s.secAct f x ∈ s.secCut (s.map f u) := by
  refine (s.secCut_mem _ _).2 (((s.secCut_mem _ _).1 h).mono (fun a ha => ?_))
  exact (s.map_comp f (x.1 a) _).le.trans (s.monotone_map f ha)

def Stable (x : s.sec A) (a : s.Node) := ∀ b ≥ a, s.Compat x.1 b

theorem stable_mem (x : s.sec A) (a : s.Node) (h : s.Stable x a) (u : Cut A) (hx : x ∈ s.secCut u)
    : s.map (x.1 a) a.j.c ≤ u := by
  have same : ∀ b ≥ a, s.map (x.1 b) b.j.c = s.map (x.1 a) a.j.c := by
    apply Node.induction
    · rfl
    intro b hba eq k e
    rw [h b hba k e, s.map_comp, e.hit, eq]
  obtain ⟨b, hba, H⟩ := s.eventually_denseFilter.mp ((s.secCut_mem _ _).mp hx) a
  exact (same b hba).symm.le.trans (H b le_rfl)

theorem mem_of_stable (x : s.sec A) (u : Cut A) (h : ∀ a, s.Stable x a → s.map (x.1 a) a.j.c ≤ u)
    : x ∈ s.secCut u := by
  apply (s.secCut_mem _ _).2
  apply s.eventually_denseFilter.mpr
  intro a
  obtain ⟨b, hba, H⟩ := s.eventually_denseFilter.mp (s.ever x) a
  exact ⟨b, hba, fun c hcb => h c (fun d hdc => H d (hcb.trans hdc))⟩

/-- Every probe supplies a section in the probe cut with full support there. -/
theorem generic (j : s.Probe)
    : ∃ x : s.sec j.X, x ∈ s.secCut j.c ∧ ∀ v, x ∈ s.secCut v → j.c ≤ v := by
  let Q (a : s.Node) (v : s.DataAt j.X a) := s.map v a.j.c = j.c
  have loc (a : s.Node) : ∃ b ≥ a, ∃ v, Q b v := by
    -- The first projection refines the current probe. The second hits the requested cut.
    let k : s.Probe := ⟨_, s.box a.j.c j.c⟩
    let e : s.Edge a.j k := ⟨P.fst _ _, s.map_fst_box _ _⟩
    exact ⟨_, a.le_child e, P.snd _ _, s.map_snd_box _ _⟩
  obtain ⟨x, hx⟩ := s.patch Q loc (Eventually.of_forall fun a v hv k e => by
    unfold Q restrictData
    rw [s.map_comp, e.hit]
    exact hv)
  refine ⟨x, (s.secCut_mem _ _).mpr (hx.mono fun _ h => h.le), ?_⟩
  intro v hv
  obtain ⟨b, _, hb⟩ := s.eventually_denseFilter.mp (hx.and ((s.secCut_mem _ _).mp hv)) ⟨j, .root j⟩
  obtain ⟨hit, le⟩ := hb b le_rfl
  exact hit.symm.le.trans le

theorem lifts
    (pb : s.WeakPB) (f : Hom A B) (u : Cut A) (y : s.sec B) (hy : y ∈ s.secCut (s.map f u))
    : ∃ x ∈ s.secCut u, y - s.secAct f x ∈ s.secCut ⊥ := by
  let Q (a : s.Node) (v : s.DataAt A a) : Prop :=
    s.map v a.j.c ≤ u ∧ s.map (y.1 a - P.comp f v) a.j.c ≤ ⊥
  have loc (a : s.Node) : ∃ c ≥ a, ∃ v, Q c v := by
    obtain ⟨b, hba, hb⟩ := s.eventually_denseFilter.mp ((s.ever y).and ((s.secCut_mem _ _).1 hy)) a
    obtain ⟨compat, image⟩ := hb b le_rfl
    obtain ⟨D, p, q, w, hp, hq, hh⟩ := pb (y.1 b) f _ _ image
    let e : s.Edge b.j ⟨D, w⟩ := ⟨p, hp⟩
    refine ⟨_, hba.trans (b.le_child e), q, hq, ?_⟩
    rw [compat _ e]
    exact hh.le
  have persist
      : ∀ᶠ a in s.denseFilter, ∀ v, Q a v →
        ∀ k (e : s.Edge a.j k), Q (a.child e) (s.restrictData v e) := by
    refine (s.ever y).mono ?_
    rintro a hy v ⟨h1, h2⟩ k e
    unfold Q restrictData
    rw [s.map_comp, e.hit, hy _ e, ← P.comp_assoc, ← P.sub_comp, s.map_comp, e.hit]
    exact ⟨h1, h2⟩
  obtain ⟨x, hx⟩ := s.patch Q loc persist
  exact ⟨x, (s.secCut_mem _ _).mpr (hx.mono fun _ h => h.1),
    (s.secCut_mem _ _).mpr (hx.mono fun _ h => h.2)⟩

/-- Sections modulo those vanishing on the probe cut eventually. -/
abbrev point (A) := s.sec A ⧸ s.secCut ⊥
abbrev proj (A) : s.sec A →+ s.point A := QuotientAddGroup.mk' _

def pointAct (f : Hom A B) : s.point A →+ s.point B :=
  QuotientAddGroup.map _ _ (s.secAct f) (by
    intro x hx
    change s.secAct f x ∈ s.secCut ⊥
    simpa using s.secCut_act f ⊥ x hx)

theorem pointAct_proj (f : Hom A B) (x : s.sec A)
    : s.pointAct f (s.proj A x) = s.proj B (s.secAct f x) :=
  rfl

def pointCut (u : Cut A) : AddSubgroup (s.point A) := (s.secCut u).map (s.proj A)

theorem pointCut_proj (u : Cut A) (x : s.sec A) : s.proj A x ∈ s.pointCut u ↔ x ∈ s.secCut u := by
  rw [pointCut, ← AddSubgroup.mem_comap, QuotientAddGroup.comap_map_mk',
    sup_eq_right.mpr (s.secCut_mono bot_le)]

theorem surj_proj (A) : Function.Surjective (s.proj A) := QuotientAddGroup.mk'_surjective _

/-- The action on points is determined by its values on projected sections. -/
theorem pointAct_eq {f : Hom A B} {g : s.point A →+ s.point B}
    (h : ∀ x, s.proj B (s.secAct f x) = g (s.proj A x)) : s.pointAct f = g := by
  refine AddMonoidHom.ext ((s.surj_proj A).forall.mpr fun x => ?_)
  exact (s.pointAct_proj f x).trans (h x)

theorem pointCut_map (pb : s.WeakPB) (f : Hom A B) (u : Cut A)
    : s.pointCut (s.map f u) = (s.pointCut u).map (s.pointAct f) := by
  -- Compare the images of the section subgroups under the two maps to the quotient.
  rw [pointCut, pointCut, AddSubgroup.map_map]
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hd⟩ := s.lifts pb f u y hy
    exact ⟨x, hx, (QuotientAddGroup.eq_iff_sub_mem.mpr hd).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, s.secCut_act f u x hx, rfl⟩

theorem pointCut_comap (f : Hom A B) (v : Cut B)
    : s.pointCut (s.comap f v) = (s.pointCut v).comap (s.pointAct f) := by
  ext b
  obtain ⟨x, rfl⟩ := s.surj_proj A b
  rw [s.pointCut_proj, AddSubgroup.mem_comap, s.pointAct_proj, s.pointCut_proj, s.secCut_mem,
    s.secCut_mem]
  apply eventually_congr
  exact Eventually.of_forall fun a => ((s.gc f _ _).symm.trans (by rw [← s.map_comp]; rfl))

def realize (pb : s.WeakPB) : Model s where
  El := s.point
  act := s.pointAct
  sub := s.pointCut
  act_id A := by
    refine s.pointAct_eq fun x => ?_
    exact congrArg (s.proj A) (Subtype.ext (funext fun _ => P.id_comp _))
  act_comp f g := by
    refine s.pointAct_eq fun x => ?_
    rw [AddMonoidHom.comp_apply, pointAct_proj, pointAct_proj]
    exact congrArg _ (Subtype.ext (funext fun _ => P.comp_assoc _ _ _))
  act_add f g := by
    refine s.pointAct_eq fun x => ?_
    rw [AddMonoidHom.add_apply, pointAct_proj, pointAct_proj, ← _root_.map_add]
    exact congrArg _ (Subtype.ext (funext fun _ => P.add_comp _ _ _))
  sub_le {A} u v := by
    constructor
    · intro h
      obtain ⟨x, hx, det⟩ := s.generic ⟨A, u⟩
      exact det v ((s.pointCut_proj _ _).mp (h ((s.pointCut_proj _ _).mpr hx)))
    · intro h
      exact AddSubgroup.map_mono (s.secCut_mono h)
  sub_top A := by
    apply top_unique
    intro a _
    obtain ⟨x, rfl⟩ := s.surj_proj _ a
    rw [pointCut_proj, secCut_mem]
    exact Eventually.of_forall (fun _ => le_top)
  sub_bot A := QuotientAddGroup.map_mk'_self _
  sub_inf u v := by
    ext a
    obtain ⟨x, rfl⟩ := s.surj_proj _ a
    simp only [AddSubgroup.mem_inf, pointCut_proj, secCut_mem, le_inf_iff, eventually_and]
  sub_map := s.pointCut_map pb
  sub_comap := s.pointCut_comap

/--
Every seed satisfying the weak pullback rule has a concrete
realization preserving meets, even in the MacNeille sense.
-/
public theorem WeakPB.exists_model {s : Seed P Cut} (pb : s.WeakPB)
    : ∃ m : Model.{u, v, w, max u v w} s, m.Intersection := by
  refine ⟨s.realize pb, ?_⟩
  intro A v S h
  change ∀ a : s.point A, (∀ u ∈ S, a ∈ s.pointCut u) → a ∈ s.pointCut v
  intro a
  obtain ⟨x, rfl⟩ := s.surj_proj _ a
  simp only [pointCut_proj]
  intro hx
  exact s.mem_of_stable _ _ (fun _ ha => h _ (fun u hu => s.stable_mem _ _ ha u (hx u hu)))

end Seed

end OAI.NumberTheory.BSD.RADCOM.Builder
