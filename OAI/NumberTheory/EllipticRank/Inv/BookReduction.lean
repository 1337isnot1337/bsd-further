/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Inv.Filing
import Mathlib.Data.Finset.Preimage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Filing
open scoped Classical

def Licensed (C : P.Cabinet) : P.Ticket → Prop
  | .menu m => m.keys ⊆ C.tokens
  | .cut f _ => C.Knows f
  | .trade t => t.input.All (· ∈ C.tokens) ∧ t.output.All (· ∈ C.tokens)
  | .add j => ∀ i, (j.list.slot i).slots.All (Catalog.Slot.All (· ∈ C.tokens))

/-- Selecting the entries made with an injective constructor cannot increase the count. -/
private theorem bounded_preimage {α β : Type*} (s : Finset β) (f : α → β)
    (hf : Function.Injective f) :
    ∃ t : Finset α, t.card ≤ s.card ∧ ∀ a, a ∈ t ↔ f a ∈ s := by
  refine ⟨s.preimage f hf.injOn, ?_, fun _ => Finset.mem_preimage⟩
  rw [Finset.card_preimage]
  exact Finset.card_filter_le ..

/-- Take the preimage under `key` to discard auxiliary slots and count each token once. -/
private theorem footprint (x : SlotList P.C.tokens.Slot)
    (h : x.All (Catalog.Slot.All P.Good)) :
    ∃ s : Finset P.C.Tok,
      s.card ≤ x.size ∧ (∀ t ∈ s, P.Good t) ∧
      ∀ s' : Finset P.C.Tok, s ⊆ s' → x.All (Catalog.Slot.All (· ∈ s')) := by
  obtain ⟨tokens, bound, mem⟩ := bounded_preimage (Finset.univ.image x.slot)
    Catalog.Slot.key (fun _ _ => Catalog.Slot.key.inj)
  refine ⟨tokens, ?_, ?_, ?_⟩
  · refine bound.trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_univ]
    exact le_rfl
  · intro t ht
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((mem t).mp ht)
    specialize h i
    rw [hi] at h
    exact h
  · intro s' sub i
    cases e : x.slot i with
    | aux => trivial
    | key t =>
      exact sub ((mem t).mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩))

/-- Collect tokens needed by one ticket. -/
private theorem distill (q : P.Ticket) :
    ∃ s : Finset P.C.Tok, s.card ≤ P.s.M ^ 5 ∧ (∀ t ∈ s, P.Good t) ∧
      ∀ C : P.Cabinet, s ⊆ C.tokens → Licensed C q := by
  cases q with
  | menu m => exact ⟨m.keys,by pay [m.card],m.good,fun _ h => h⟩
  | cut f g =>
    exact ⟨{f.k},by rw [Finset.card_singleton]; pay,
      by simpa using g.child false,fun _ h => h (Finset.mem_singleton_self _)⟩
  | trade t =>
    obtain ⟨s,l,g,r⟩ := footprint ((t.input.prod t.output).map .key) (by
      simpa only [slot_simp] using And.intro t.in_good.2 t.out_good.2)
    simp only [slot_simp] at l r
    exact ⟨s,by pay [l,t.in_good.1,t.out_good.1],g,fun _ h => r _ h⟩
  | add j =>
    obtain ⟨s,l,g,r⟩ := footprint (Block.pi j.list.slot).slots (by
      simpa only [slot_simp] using j.good)
    simp only [slot_simp] at r
    exact ⟨s,l.trans j.total,g,fun _ h => r _ h⟩

end Filing

open Filing

/-- Reduce to solving books: collect tokens required by given tickets,
close cabinet, ensure trades nonempty. -/
theorem of_books {E : P.Extra} (hs : ∀ B : P.Book, B.Solved E) : Contract E := by
  classical
  intro s card
  choose u bd g lic using distill (P := P)
  obtain ⟨C,h⟩ := cabinet (s.biUnion u) (by
    refine (Finset.card_biUnion_le_card_mul s u _ (fun q _ => bd q)).trans ?_
    pay [card]) (by
      intro t m
      obtain ⟨q,_,m⟩ := Finset.mem_biUnion.mp m
      exact g q _ m)
  have L {q} (hq : q ∈ s) : Licensed C q :=
    lic q C (fun _ m => h (Finset.mem_biUnion.mpr ⟨q,hq,m⟩))
  -- A joint or trade is requested exactly when its ticket belongs to s.
  obtain ⟨joints, nj, memJoint⟩ := bounded_preimage s Ticket.add (fun _ _ => Ticket.add.inj)
  obtain ⟨trades, nt, memTrade⟩ := bounded_preimage s Ticket.trade (fun _ _ => Ticket.trade.inj)
  have tr {t} (ht : t ∈ insert (Trade.idle P) trades) : Licensed C (.trade t) := by
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact ⟨SlotList.all_nil, SlotList.all_nil⟩
    · exact L ((memTrade t).mp h)
  let B : P.Book := {
    toCabinet := C
    joints := joints
    nj := nj.trans card
    joint h := L ((memJoint _).mp h)
    trades := insert (Trade.idle P) trades
    nt := (Finset.card_insert_le ..).trans (by pay [nt, card])
    ne := Finset.insert_nonempty ..
    input h := (tr h).1
    output h := (tr h).2 }
  obtain ⟨p,r,hp,hr,honest⟩ := hs B
  refine ⟨p,r,hp.blanket,hr,fun q m => ?_⟩
  cases q with
  | menu => exact hp.menu (L m)
  | cut => exact hp.cut (L m)
  | trade t => exact honest t (Finset.mem_insert_of_mem ((memTrade t).mpr m))
  | add j => exact hp.joint ((memJoint j).mpr m)

end OAI.NumberTheory.EllipticRank.Inv.Palette
