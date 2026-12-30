/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.NSA.Opack

public import OAI.NumberTheory.RankCircuits.Ramp.Tagged
public import OAI.NumberTheory.RankCircuits.Ramp.HChannel
public import OAI.NumberTheory.RankCircuits.Ramp.Size

/-!
Uniform TV matcher for internal channels.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf

variable {G : Scale} {P Q A B : Obj.{0}}

@[internal] def Pairing (K L : HChannel P) (r : ℝˢ) : Prop :=
  ★(TVPair K L r)

/-- Uniform matching through G. -/
def Relates (G : Scale) (K L : HChannel P) : Prop :=
  ∃ r, G.Tiny r ∧ Pairing K L r

open HChannel

theorem Relates.refl (K : HChannel P) : Relates G K K :=
  ⟨0, by trop, by standardize; exact TVPair.refl K⟩

theorem Relates.pull {K L : HChannel P} (h : Relates G K L) (f : Q ⟶ᵢ P) :
    Relates G (pull K f) (pull L f) := by
  obtain ⟨r,tr,h⟩ := h
  exact ⟨r,tr, by standardize with h; exact h.pull f⟩

theorem Relates.prod {K L K' L' : HChannel P} (h : Relates G K L) (h' : Relates G K' L') :
    Relates G (prod K K') (prod L L') := by
  obtain ⟨r,tr,h⟩ := h
  obtain ⟨s,ts,h'⟩ := h'
  exact ⟨r+s, by trop, by standardize with h h'; exact h.prod h'⟩

@[internal] def hot [f : HFinite A] [n : Nonempty A]
    (C : P ⟶ᵢ A ⟶ᵢ ℝˢ) : HChannel P :=
  ★(letI := f; letI := n; heat C)

theorem relates_tagged
    [fp : HFinite P] [np : Nonempty P] [fa : HFinite A] [na : Nonempty A] [fb : HFinite B]
    (big : 1 ≺ G.v) (size : G.Mod (info A))
    (C D : P ⟶ᵢ A ⟶ᵢ ℝˢ) (t : P ⟶ᵢ B) (move : B ⟶ᵢ HPerm A)
    (c : ∀ p, ∃ y, C p y ≤ 0)
    (d : ∀ p, ∃ y, D p y ≤ 0)
    (h : ∀ p y,
      let z := move (t p) y
      ∀ M, G.Mod M → min (C p y) (D p z) ≤ M → G.Tiny (D p z - C p y)) :
    Relates G (prod (hot C) (delta t)) (prod (hot D) (delta t)) := by
  -- Maximize the error where at least one cost is at most M.
  have peak (M : ℝˢ) (m0 : 0 ≤ M) : ∃ p y,
      min (C p y) (D p (move (t p) y)) ≤ M ∧
      ∀ q x, min (C q x) (D q (move (t q) x)) ≤ M →
        |D q (move (t q) x) - C q x| ≤ |D p (move (t p) y) - C p y| := by
    standardize with fp np fa c m0
    let S : Set (P × A) := {u | min (C u.1 u.2) (D u.1 (move (t u.1) u.2)) ≤ M}
    obtain ⟨p⟩ := np
    obtain ⟨y, hy⟩ := c p
    have ne : S.Nonempty := ⟨(p, y), (min_le_left ..).trans (hy.trans m0)⟩
    obtain ⟨⟨q, x⟩, hx, best⟩ := Set.exists_max_image S
      (fun u => |D u.1 (move (t u.1) u.2) - C u.1 u.2|) (Set.toFinite _) ne
    exact ⟨q, x, hx, fun p y => best (p, y)⟩
  -- This cutoff cancels the cardinality factor in the Gibbs tail.
  let M := G.v + info A
  have bm : G.Mod M := by
    unfold M
    trop
  obtain ⟨p, y, low, bound⟩ := peak M (add_nonneg (by trop) (info_nonneg A))
  have rt := (h p y M bm low).abs
  refine ⟨|D p (move (t p) y) - C p y| + hcard A * hexp (-M), ?_, ?_⟩
  · have e : hcard A * hexp (-M) = (hexp G.v)⁻¹ := by
      standardize with fa na
      rw [neg_add_rev,Real.exp_add,Real.exp_neg,Real.exp_neg,
        Real.exp_log (Nat.cast_pos.mpr Nat.card_pos),← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),one_mul]
    rw [e]
    exact rt.add (by trop [bigExp (x := G.v) (by trop) big])
  · standardize with fa na fb c d bound
    exact heat_match C D t move (abs_nonneg _) c d bound

@[internal] def boil [HFinite A] [Nonempty A] (c : P → A → ℝˢ) : HChannel P :=
  hot (opack fun p => opack (c p))

/-- Curried version of heat + tag. -/
@[internal] def tagged [HFinite A] [Nonempty A] [HFinite B]
    (C : P → A → ℝˢ) (t : P → B) : HChannel P :=
  prod (boil C) (delta (opack t))

theorem getArray [Testable P] [Testable A] {C : P → A → ℝˢ} (leg : Legal C) :
    ∃ f : P ⟶ᵢ A ⟶ᵢ ℝˢ, C = fun p y => f p y := by
  let f := opack fun x => opack (C x)
  refine ⟨f, ?_⟩
  funext p y
  unfold f
  rw [opack_apply (f:=fun x => opack (C x)) (by legal),
    opack_apply (f:=C p) (by legal)]

theorem relates_reindexed [Testable P] [Testable A]
    [fp : HFinite P] [np : Nonempty P] [fa : HFinite A] [na : Nonempty A] [fb : HFinite B]
    (big : 1 ≺ G.v) (size : G.Mod (info A))
    (C D : P → A → ℝˢ) (t : P → B) (s : P → P)
    (lc : Legal C) (ld : Legal D) (lt : Legal t) (ls : Legal s)
    (tag : ∀ p, t (s p) = t p)
    (move : B ⟶ᵢ HPerm A)
    (c : ∀ p, ∃ y, C p y ≤ 0)
    (d : ∀ p, ∃ y, D p y ≤ 0)
    (h : ∀ p y,
      let z := move (t p) y
      ∀ M, G.Mod M → min (C p y) (D (s p) z) ≤ M → G.Tiny (D (s p) z - C p y)) :
    Relates G (tagged C t) (pull (tagged D t) (opack s)) := by
  obtain ⟨s,rfl⟩ := ls.internal
  obtain ⟨t,rfl⟩ := lt.internal
  obtain ⟨C,rfl⟩ := getArray lc
  obtain ⟨D,rfl⟩ := getArray ld
  let f := opack fun p => D (s p)
  have fx (p) : f p = D (s p) := by standardize; rfl
  rw [show tagged (fun p y => C p y) t = prod (hot C) (delta t) by standardize; rfl]
  have eq : pull (tagged (fun p y => D p y) t) (opack s) =
      prod (hot f) (delta t) := by
    calc
      _ = prod (hot f) (delta (opack fun p => t (s p))) := by standardize; rfl
      _ = _ := by standardize with tag; rw [funext tag]
  rw [eq]
  refine relates_tagged big size C f t move c ?_ ?_
  · intro p; rw [fx]; exact d _
  · intro p y; rw [fx]; exact h p y

end OAI.NumberTheory.RankCircuits.Ramp
