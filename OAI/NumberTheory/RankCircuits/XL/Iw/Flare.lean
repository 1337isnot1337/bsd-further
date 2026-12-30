/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Spark
public import OAI.NumberTheory.RankCircuits.XL.Iw.Pack
public import OAI.NumberTheory.RankCircuits.XL.Iw.Dice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable
  {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

variable [Fintype ι]

variable {a b c : Multiset (Option ι)}

/-- Minimize the leading symbol among vectors in M of depth at most d detected by f. -/
lemma crest (gr : Grade D) (xm : x ∈ M) (hx : Cool D d x) (ne : f x ≠ 0) :
    ∃ a : Multiset (Option ι), a.card < d ∧
      (∃ y ∈ M, Cool D (a.card+1) y ∧ f y ≠ 0 ∧
        ∀ b, beacon a < beacon b → ink D b y = 0) ∧
      ∀ z ∈ M, Cool D d z → (∀ b, beacon a ≤ beacon b → ink D b z = 0) → f z = 0 := by
  let P := {y | y ∈ M ∧ Cool D d y ∧ f y ≠ 0}
  have nonzero (y) (hy : y ∈ P) : ∃ a, True ∧ ink D a y ≠ 0 := by
    refine ⟨0, trivial, ?_⟩
    rw [ink_zero, End.one_apply]
    exact fun e => hy.2.2 (by rw [e, map_zero])
  obtain ⟨a, _, y, ⟨ym, hy, yn⟩, nz, top, low⟩ :=
    minimal_leading_symbol P (fun _ => True) (x := x) ⟨xm, hx, ne⟩
      (fun _ h => ⟨d, h.2.1⟩) nonzero
  have ad := lt_of_not_ge fun h => nz (hy.blank a h)
  refine ⟨a, ad, ⟨y, ym, ?_, yn, fun b => top b trivial⟩, ?_⟩
  · exact gr.descend ⟨d, hy⟩ (fun b hb _ => top b trivial (beacon_lt hb))
  · intro z zm hz vanish
    by_contra zn
    obtain ⟨b, _, hb, nz⟩ := low z ⟨zm, hz, zn⟩
    exact nz (vanish b hb)

/-- Above any detected vector, build one triangularly detected at any position. -/
lemma Fire.flash (fire : Fire D n M) (gr : Grade D) (holds : Holds D M)
    (cf : ∀ i, Commute f (D i))
    (xm : x ∈ M) (hx : Cool D d x) (ne : f x ≠ 0)
    (b : Multiset (Option ι)) (hb : d + b.card ≤ n) :
    ∃ y ∈ M, Cool D (d+b.card) y ∧ ink D b (f y) ≠ 0 ∧
      ∀ c, beacon b < beacon c → ink D c (f y) = 0 := by
  obtain ⟨a, ad, ⟨z, zm, hz, zn, ztop⟩, low⟩ := crest gr xm hx ne
  obtain ⟨y, ym, hy, e⟩ := fire (a+b) (by rw [Multiset.card_add]; omega)
    (ink D a z) (holds.tint zm a) ((hz.tint a).mono (by omega))
  have yc := hy.cool
  rw [Multiset.card_add] at yc
  refine ⟨y, ym, yc.mono (by omega), ?_, ?_⟩
  · -- Lowering the spark by b matches z at a and vanishes above a.
    have lower := hy.lower gr
    have kill : f (z - ink D b y) = 0 := by
      apply low _ (M.sub_mem zm (holds.tint ym b)) ((hz.sub lower.cool).mono ad)
      intro j hj
      rw [map_sub, sub_eq_zero]
      rcases hj.eq_or_lt with he | hlt
      · rw [← beacon_inj he, gr.fuse hy.cool a b (by rw [Multiset.card_add]), e]
      · rw [ztop j hlt, lower.high hlt]
    rw [map_sub, sub_eq_zero] at kill
    rwa [commutes_ink cf, ← kill]
  · intro c hc
    rw [commutes_ink cf]
    have bc := card_beacon hc.le
    apply low _ (holds.tint ym c) ((yc.tint c).mono (by omega))
    intro j hj
    rw [gr.fuse yc j c (by have := card_beacon hj; omega)]
    exact hy.high (by rw [beacon_add, beacon_add]; exact add_lt_add_of_le_of_lt hj hc)

lemma Fire.flare [DecidableEq ι] (fire : Fire D n M) (gr : Grade D) (holds : Holds D M)
    (cf : ∀ i, Commute f (D i))
    (xm : x ∈ M) (hx : Cool D d x) (ne : f x ≠ 0)
    (t r : ℕ) (hr : Fintype.card (Option ι) = r) (budget : d + r*t ≤ n) :
    ∃ s : Finset H, p.val ^ (t ^ r) ≤ s.card ∧
      ∀ y ∈ s, ∃ z ∈ M, Cool D (d+r*t) z ∧ f z = y := by
  let B := (M ⊓ chill D (d+r*t)).map f
  let j (i : Option ι → Fin t) := pack (fun k => (i k).val)
  obtain ⟨s, hs, mem⟩ := dice (M := B) (fun i => beacon (j i)) (fun i => ink D (j i)) (by
    intro i
    have size : (j i).card ≤ r*t := by
      unfold j
      rw [card_pack]
      calc
        _ ≤ ∑ _k : Option ι, t := Finset.sum_le_sum fun k _ => (i k).isLt.le
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, hr, smul_eq_mul]
    obtain ⟨y, ym, hy, yn, yt⟩ := fire.flash gr holds cf xm hx ne (j i) (by omega)
    refine ⟨f y, ⟨y, ⟨ym, hy.mono (by omega)⟩, rfl⟩, yn, fun k hk hne => yt _ (hk.lt_of_ne ?_)⟩
    intro e
    exact hne (funext fun a => Fin.ext (congrFun (pack_injective (beacon_inj e)) a)))
  rw [Fintype.card_fun, Fintype.card_fin, hr] at hs
  refine ⟨s, hs.ge, fun y hy => ?_⟩
  obtain ⟨z, ⟨zm, hz⟩, rfl⟩ := mem y hy
  exact ⟨z, zm, hz, rfl⟩

end OAI.NumberTheory.RankCircuits.XL.Iw
