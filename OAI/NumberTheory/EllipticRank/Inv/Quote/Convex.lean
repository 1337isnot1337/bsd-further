/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Inv.Book
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {E : P.Extra} {B : P.Book} {p q : P.Table}
variable (m : Blend)

theorem Blanket.blend (l : P.Blanket p) (r : P.Blanket q) :
    P.Blanket (m.of p q) where
  mono c v _ _ _ _ h := m.le (l.mono c v h) (r.mono c v h) rfl rfl
  reindex e v s t := m.eq (l.reindex e v s t) (r.reindex e v s t) rfl rfl
  bound v A _ h c := m.abs (l.bound v A h c) (r.bound v A h c) rfl (Blend.const _)
  fresh a := m.abs (l.fresh a) (r.fresh a) (Blend.sub rfl (Blend.const _)) (Blend.const _)

theorem local_blend {c e} (l : Db.Local p c e) (r : Db.Local q c e) :
    Db.Local (m.of p q) c e where
  zero v := m.eq (l.zero v) (r.zero v) rfl (Blend.const _)
  stitch h := m.le (l.stitch h) (r.stitch h) rfl (Blend.add rfl rfl)
  scale k hk s t := m.eq (l.scale k hk s t) (r.scale k hk s t) rfl (Blend.mul rfl)
  upper h := m.le (l.upper h) (r.upper h) rfl
    (Blend.add (Blend.total fun _ => Blend.mul rfl) (Blend.const _))

theorem Prices.blend {a} (l : Prices E a p) (r : Prices E a q) :
    Prices E a (m.of p q) where
  supports c h := local_blend m (l.supports c h) (r.supports c h)
  cap t h := m.le (l.cap t h) (r.cap t h) rfl (Blend.const _)
  abs_self t h := m.le (l.abs_self t h) (r.abs_self t h) rfl (Blend.add rfl (Blend.const _))
  extra := m.mem (convex_convexHull ..) l.extra r.extra

theorem Cut.blend {f} (l : Cut p f) (r : Cut q f) :
    Cut (m.of p q) f where
  proj := m.abs l.proj r.proj (Blend.sub rfl rfl) (Blend.const _)
  rate := m.abs l.rate r.rate
    (Blend.sub (Blend.sub (m.slotTotal f.src) rfl) rfl) (Blend.const _)
  abs_ker := m.le l.abs_ker r.abs_ker rfl (Blend.add (m.slotTotal f.src) (Blend.const _))
  abs_img := m.le l.abs_img r.abs_img rfl (Blend.add rfl (Blend.const _))

theorem Joint.Adds.blend {j} (l : Joint.Adds p j) (r : Joint.Adds q j) :
    Joint.Adds (m.of p q) j :=
  m.abs l r (Blend.sub rfl (m.slotTotal j.list)) (Blend.const _)

theorem Cap.blend {u v : P.C.Tok → ℝ} (l : P.Cap u) (r : P.Cap v) :
    P.Cap (m.of u v) where
  nn t := m.le (l.nn t) (r.nn t) (Blend.const _) rfl
  le t := m.le (l.le t) (r.le t) rfl (Blend.const _)
  offer k := m.le (l.offer k) (r.offer k) rfl (Blend.const _)

/-- Blend tables satisfying the quote laws. -/
theorem Book.Quoted.blend (l : B.Quoted E p) (r : B.Quoted E q) :
    B.Quoted E (m.of p q) where
  blanket := l.blanket.blend m r.blanket
  menu h := (l.menu h).blend m (r.menu h)
  cut h := (l.cut h).blend m (r.cut h)
  joint h := (l.joint h).blend m (r.joint h)

/-- Payoffs affine in block prices. -/
theorem Trade.payoff_blend (t : P.Trade) :
    m.Mix (t.payoff p) (t.payoff q) (t.payoff (m.of p q)) := by
  cases t with
  | reset x y =>
    simp only [payoff]
    apply Blend.mul
    exact Blend.sub (Blend.sub (Blend.mul rfl) (m.slotTotal x.l)) (m.slotTotal y.l)
  | «cash» d _ x =>
    simp only [payoff, Coupon.ask]
    apply Blend.div
    refine Blend.sub ?_ (Blend.const d.S)
    exact Blend.sub (Blend.mul (m.slotTotal x.l)) (Blend.mul (Blend.avg fun _ => rfl))
  | split f g earn =>
    cases earn
    · exact Blend.const 0
    · simp only [payoff, Db.rebate]
      exact Blend.total fun _ => Blend.mul (Blend.sub rfl rfl)

end OAI.NumberTheory.EllipticRank.Inv.Palette
