/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Gate.Contract
import OAI.NumberTheory.EllipticRank.Inv.Quote.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems _root_.OAI.NumberTheory.EllipticRank.Inv Arrow
open Palette

section
variable {t : Script} {r : Shard} {p q : t.Price r}

private theorem direct_mix {x : Cast t r} (w : Blend) (hp : x.Direct p) (hq : x.Direct q) :
    x.Direct (w.of p q) where
  plain test h good :=
    w.eq (hp.plain test h good) (hq.plain test h good) rfl (Blend.const (x.physical test))
  winner j := by
    refine w.le (hp.winner j) (hq.winner j) (Blend.const (x.score j)) ?_
    apply Blend.add _ (Blend.const t.I.dust)
    apply Blend.sub
    · exact Blend.add (Blend.const _) (Blend.mul rfl)
    · apply Blend.mul
      apply Blend.avg
      intro i
      rfl

-- Allow the error to vary affinely with the prices, as it does in `keeps`.
private theorem echo_mix (w : Blend)
    {L : Lyric (t.S r)} {X Y A B C D : t.Mark} {i j k : ℝ}
    (hp : L.Echo (t.lyr r p) i X Y A B C D) (hq : L.Echo (t.lyr r q) j X Y A B C D)
    (h : w.Mix i j k) : L.Echo (t.lyr r (w.of p q)) k X Y A B C D := by
  unfold Lyric.Echo at *
  refine w.le hp hq rfl (Blend.add ?_ h)
  exact Blend.add (Blend.const (4 * (t.S r).vol)) rfl

private theorem voice_mix (w : Blend) (hp : t.Voice r p) (hq : t.Voice r q) :
    t.Voice r (w.of p q) where
  graph x hx := by
    constructor
    · exact w.le (hp.graph _ hx).1 (hq.graph _ hx).1 rfl (Blend.const _)
    · exact w.le (hp.graph _ hx).2 (hq.graph _ hx).2 (Blend.const _)
        (Blend.add rfl (Blend.const _))
  playAdd x y hx hy h :=
    echo_mix w (hp.playAdd x y hx hy h) (hq.playAdd x y hx hy h) (Blend.const t.s)
  lane x L hx := echo_mix w (hp.lane x L hx) (hq.lane x L hx) (Blend.const t.s)
  post s x hs hx h := echo_mix w (hp.post s x hs hx h) (hq.post s x hs hx h) (Blend.const t.s)
  pre s x hs hx h := echo_mix w (hp.pre s x hs hx h) (hq.pre s x hs hx h) (Blend.const t.s)
  missing x hx h := echo_mix w (hp.missing x hx h) (hq.missing x hx h) (Blend.const t.s)
  square x y z n hx hy hz hn h :=
    echo_mix w (hp.square x y z n hx hy hz hn h) (hq.square x y z n hx hy hz hn h) (Blend.const t.s)
  keeps x hx u n h := by
    refine echo_mix w (hp.keeps x hx u n h) (hq.keeps x hx u n h) ?_
    exact Blend.add (Blend.sub (Blend.const n) rfl) (Blend.const t.s)
  keepsSlot s hs u n h :=
    w.le (hp.keepsSlot s hs u n h) (hq.keepsSlot s hs u n h) rfl (Blend.const _)
  active x e nn h := by
    unfold Active
    exact w.le (hp.active x e nn h) (hq.active x e nn h) (Blend.const _)
      (Blend.add rfl (Blend.const _))

end

namespace Cast

variable {t : Script} {r : Shard} {x : Cast t r} {m : x.Meets}

theorem convex_extra (menu : (x.palette m).Menu) : Convex ℝ (x.extra m menu) := by
  apply Blend.convex (fun p => x.Direct p ∧ t.Voice r p)
  rintro w p q ⟨hp, vp⟩ ⟨hq, vq⟩
  exact ⟨direct_mix w hp hq, voice_mix w vp vq⟩

/-- Menu guarantees give both Gate commitments. -/
theorem unwrap
    {menu : (x.palette m).Menu} {p : (x.palette m).Table} (h : Palette.Prices (x.extra m) menu p)
    : x.Direct p ∧ t.Voice r p :=
  convexHull_min (le_refl _) (convex_extra menu) h.extra
