/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Frost.Mark
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Desk
public import OAI.NumberTheory.RankCircuits.Flow.Marginal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Flow (Deck Packet Ctx)

structure Sprig {F : Flow} (x y : Deck F A) : Prop where
  under : x.Under y
  ent : x.ent = y.ent

variable [Grading P]

lemma sprig_merge {c : Ctx P.flow} {x : Desk P c.Ω} (h : Merge c x)
    (f : c.Ω → A) (s : c.I → ℝ) :
    Sprig (Deck.mk x.ctx 0 f) (Deck.mk c s f) where
  under := (Deck.under_mk ..).mpr (h.dom _)
  ent := by rw [Deck.ent_mk, Deck.ent_mk]; exact h.H _

/-- Pack one signal, preserving entropy. -/
def clasp (x : Desk P α) (f : α → A) : Packet P.flow A :=
  ⟨(Grading.image x f).choose.bundle,Subtype.val,Subtype.val_injective⟩

namespace clasp
variable (x : Desk P α) (f : α → A)

lemma ht : (clasp x f).desk.2.ht ≤ x.ht :=
  (Grading.image x f).choose_spec.ht

lemma ent : (clasp x f).deck.ent = x.H f :=
  (clasp x f).ent_deck.trans (Grading.image x f).choose_spec.e

lemma carries : x.Carries f (clasp x f).desk.2 (clasp x f).signal :=
  (Grading.image x f).choose_spec.carry

lemma sprig : Sprig (clasp x f).deck (Deck.mk x.ctx 0 f) where
  under := (Deck.under_mk ..).mpr (Grading.image x f).choose_spec.dom
  ent := by rw [ent, Deck.ent_mk]

end clasp

variable (p : Packet P.flow A) (q : Packet P.flow B)

/-- Independent merge of two packets. -/
def meld : Packet P.flow (A × B) where
  desk := (p.desk.2.pair q.desk.2).bundle
  signal a := (p.signal a.1, q.signal a.2)
  inj _ _ h := Prod.ext (p.inj (congrArg Prod.fst h)) (q.inj (congrArg Prod.snd h))

variable [AddCommGroup A] [AddCommGroup B]

/-- Pack a linear image. -/
def route (f : A →+ B) : Packet P.flow B :=
  clasp p.desk.2 (f ∘ p.signal)

section
variable (f : A →+ B)

/-- Reveal and take residual. -/
def slice : Packet P.flow A :=
  ⟨(p.desk.2.reveal (f ∘ p.signal)).k.bundle, p.signal, p.inj⟩

lemma slice_under : (slice p f).deck.Under p.deck :=
  (Deck.under_mk ..).mpr
    ((p.desk.2.reveal (f ∘ p.signal)).kernel.dom.comp p.signal)

lemma slice_kernel : Deck.Kernel p.deck f (slice p f).deck where
  le := (slice_under ..).le
  zero := by
    apply (Deck.ent_mk ..).trans
    exact (p.desk.2.reveal _).kernel.trivial
  size := by
    rw [p.ent_deck, (slice p f).ent_deck, Flow.Packet.deck, Deck.map_mk, Deck.ent_mk]
    let r := p.desk.2.reveal (f ∘ p.signal)
    change p.desk.2.e ≤ r.k.e + p.desk.2.H (f ∘ p.signal)
    rw [r.kernel.e, sub_add_cancel]

end

section
variable {I : Type} [Fintype I] (r : I → Packet P.flow A)
abbrev foldContext := Ctx.pi fun i => (r i).desk.2.ctx

/-- Independent merge of a family. -/
def foldPackets : Packet P.flow (I → A) where
  desk := (Grading.merge (foldContext r)).choose.bundle
  signal a i := (r i).signal (a i)
  inj _ _ h := funext fun i => (r i).inj (congrFun h i)

end

end OAI.NumberTheory.RankCircuits.Frost
