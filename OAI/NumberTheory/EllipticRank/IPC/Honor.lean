/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.IPC.Fresh
public import OAI.NumberTheory.EllipticRank.IPC.Core
import OAI.NumberTheory.EllipticRank.Inv.Quote.Mapped

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

namespace Stage

variable {S T : D.Stage} {m : P.Menu} {u : P.Mask} {ws : Warm P} {p : P.Table}

structure AGREEMENT (S : D.Stage) (m : P.Menu) (u : P.Mask) (ws : Warm P) (p : P.Table) : Prop
    extends S.Model S where
  ink : S.ink ≤ P.s.H
  has : ∀ v l, m.fits l → S.wallet.Has ((back ws v).slots.prod (l.map u.play.slot))
  agrees : ∀ v (A : Block _ _), m.fits A.slots → p.cost v A = S.wallet.quotes ws u v A

private lemma supply_reveals (c : Ctx P.C.Sym) {Q : Flow.Ports} (s : c.I → ℝ) :
    (P.supply.ctx c).reveals (P := Q) s = (P.C.offer.ctx c).reveals s := by
  have same (i : P.C.Slot) (d : ℝ) (f : c.Ω → P.C.Sym i) :
      Test.exact (P := Q) d (P.supply.alphabet i ∘ f) =
        Test.exact d (P.C.offer.alphabet i ∘ f) := by
    cases i <;> rfl
  exact Finset.sum_congr rfl (fun i _ => same (c.slot i) (s i) (c.sym i))

/-- The supplied draw already reads the requested labels. Use invariance
under masking to compare its price with the agreed quote. -/
lemma AGREEMENT.reads (h : AGREEMENT S m u ws p)
    (g : S.Model T) (v) (a : D.Draw (back ws v).slots) (ma : a.box ⊆ T.box)
    (c : Ctx P.C.Sym) (fits : m.fits (P.C.offer.ctx c).toSlotList)
    (z : D.Fresh c.toSlotList) (mx : (importTag z).box ⊆ T.box)
    (d : Disjoint a.box (importTag z).box)
    (r : D.Box) (er : T.box \ (a.box ∪ (importTag z).box) = r) :
    D.Reads T.τ p v
      (widen (tray r) + a.showAt v (back ws v))
      (S.wallet.q.cost v (back ws v)) (P.C.offer.ctx c) (D.label c z) := by
  intro s t
  let A : Block P.C.Sym (P.K.ports v) := ⟨c, s, t⟩
  let B := (back ws v).prod (A.map P.supply)
  let x := importTag z
  have sub : (a.pair x d).box ⊆ T.box := by
    rw [Draw.pair_box]
    exact Finset.union_subset ma mx
  have one : x.showAt v (A.map P.supply) =
      (D.test v ((P.C.offer.ctx c).reveals s + t)).pull (D.label c z) := by
    rw [Draw.show_pull]
    change (D.test v _).pull ((importTag z).read (P.supply.ctx c)) = _
    rw [import_label, ← supply_reveals]
    rfl
  have eq : T.watch v B (a.pair x d) =
      widen (tap D.y.sym) + (widen (tray r) + a.showAt v (back ws v)) +
      (D.test v ((P.C.offer.ctx c).reveals s + t)).pull (D.label c z) := by
    unfold B
    rw [watch, base, Draw.pair_box, er, map_add, Draw.show_pair, one]
    abel
  dsimp only
  rw [← eq]
  have price := ((Block.Same.refl (back ws v)).prod (u.map_offer A)).cost
    (h.state.invariant h.ready)
  refine ⟨g.sound.toSafe.watch_valid v B sub, (h.agrees v (A.map P.C.offer) fits).trans ?_⟩
  exact congrArg (· - S.wallet.q.cost v _) (price.trans (g.cost v B (a.pair x d) sub))

lemma AGREEMENT.start (h : AGREEMENT S m u ws p) (v) :
    ∃ (T : D.Stage) (a : D.Draw (back ws v).slots),
      S.Model T ∧ a.box ⊆ T.box ∧ (v = none → T = S) := by
  cases v with
  | none => exact ⟨S,Draw.nil _,h.toModel,by
      rw [Draw.box_empty _ (inferInstanceAs (IsEmpty Empty))]; exact Finset.empty_subset _,fun _ => rfl⟩
  | some v =>
    have fits : m.fits (.nil _) :=
      ⟨by rw [SlotList.size_nil]; exact Nat.zero_le _,SlotList.all_nil⟩
    obtain ⟨T,a,g,ma⟩ := h.state.draw h.ready (h.has (some v) _ fits).left
    exact ⟨T,a,g,ma,nofun⟩

private lemma rest_put {a b c : D.Box} (d : Disjoint c b) :
    (c ∪ b) \ (a ∪ b) = c \ a := by
  ext; simp; grind [Finset.disjoint_left.mp d]

lemma AGREEMENT.quote (h : AGREEMENT S m u ws p) : D.Quote m p where
  fresh v := by
    obtain ⟨T,a,g,ma,e⟩ := h.start v
    let side := widen (tray (T.box \ a.box)) + a.showAt v (back ws v)
    have watch : T.watch v (back ws v) a = widen (tap D.y.sym) + side := by
      rw [Stage.watch,base,map_add,add_assoc]
    refine ⟨T.τ,side,g.sound.y,watch ▸ g.sound.toSafe.watch_valid v _ ma,?_,?_⟩
    · rintro rfl
      have empty : a.box = ∅ := Draw.box_empty _ (inferInstanceAs (IsEmpty Empty))
      refine ⟨tray T.box,?_,tray_stamp ..,g.sound.good,g.sound.leak.trans ?_⟩
      · have showZero : a.showAt none (back ws none) = 0 := by
          erw [Draw.show_noop]
          simp [empty]
        simp [side, empty, showZero]
      · apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_right (e rfl ▸ h.ink) h.ready.leak_nn
    · intro c fits z d
      have supply := import_supply z d
      have dis := g.sound.toSafe.dis supply
      have o := T.opens supply
      have tr : (T.plus (importTag z).box).τ = T.τ.enlarge z.roots := by
        rw [τ_plus, import_sites]
      rw [← watch, ← g.cost _ _ _ ma, ← tr]
      exact h.reads (g.more o) v a (ma.trans o.sub) c fits z Finset.subset_union_right
        (dis.mono_left ma) _ (rest_put dis)

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
