/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Leaf
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Panel

/-!
# Cube lower bound from power gains

For a panel on one transverse leg, use cubes of the book to show that
large volume gains of powers imply a metric lower bound. At each leaf:
* both boxes are products of contacts;
* hence book weight is the contact value times the number of legs;
* the leaf pair is isomorphic to the prescribed power pair (the *same*
  row permutation for both boxes, thanks to involutivity);
* therefore the ordinary volume gain is large;
* hence by ordinary score convexity we have a good raw half cost.

The metric lower bound then lets us apply the panel's hall guarantee
using just one layout.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Panel

open OAI.NumberTheory.HeckeWeil G T Stamp Filter Layout AR
open scoped Classical

variable
  {τ : Type} {D : Decor τ} {t : τ}
  {b : Book D} {d : Book.Distances D} {f : Fare} {p : Panel (D.Let (.one t))}

private structure Pair
    (b : Book D) (p : Panel (D.Let (.one t))) (f : Fare)
    (L : Layout τ) (i : Slots) (x y : QBox i (D.Let L))
    : Prop where
  gx : x.Good
  gy : y.Good
  wx : b.weigh L i x = Fintype.card L.idx * f.w p.P
  wy : b.weigh L i y = Fintype.card L.idx * f.w p.P
  mono : ∀ j, L.tag j = t
  ne : Nonempty L.idx
  iso : ∃ e g, (p.P.power L.idx).Iso x e g ∧ (p.Q.power L.idx).Iso y e g

variable {L : Layout τ} {i : Slots} {x y u v : QBox i (D.Let L)}

private lemma Pair.symm (h : Pair b p f L i x y) : Pair b p f L i y x := by
  refine ⟨h.gy,h.gx,h.wy,h.wx,h.mono,h.ne,?_⟩
  obtain ⟨e,g,hx,hy⟩ := h.iso
  have hi : p.P.Iso p.Q p.S (.refl _) := p.P.iso_perm p.S
  have hj : p.Q.Iso p.P p.S (.refl _) := hi.symm.congr
    (fun a => p.S.injective ((p.S.apply_symm_apply a).trans (p.invol a).symm))
    (fun _ => rfl)
  exact ⟨_,_,(hi.power (.refl _)).trans hy, (hj.power (.refl _)).trans hx⟩

private lemma Pair.prod (h : Pair b p f L i x y) (k : Pair b p f L i u v)
    (s : b.Sound d) :
    Pair b p f (L ++ₗ L) (i.prod i) (double D L i x u) (double D L i y v) := by
  have hc : Fintype.card (L ++ₗ L).idx = _ := Fintype.card_sum
  refine ⟨good_double h.gx k.gx, good_double h.gy k.gy, ?_, ?_, Sum.rec h.mono k.mono,
    h.ne.map Sum.inl, ?_⟩
  · rw [s.double _ _ h.gx k.gx, h.wx, k.wx, hc, Nat.cast_add, add_mul]
  · rw [s.double _ _ h.gy k.gy, h.wy, k.wy, hc, Nat.cast_add, add_mul]
  · obtain ⟨_,_,a,c⟩ := h.iso; obtain ⟨_,_,au,cv⟩ := k.iso
    exact ⟨_,_,
      ((p.P.iso_power_sum L.idx L.idx).trans (a.prod au)).trans
        ((x.prod u).iso_relabel (pack L L D.alpha)),
      ((p.Q.iso_power_sum L.idx L.idx).trans (c.prod cv)).trans
        ((y.prod v).iso_relabel (pack L L D.alpha))⟩

variable
  (s : b.Sound d)
  (dom : ∀ (L : Layout τ),
    (∀ j, L.tag j = t) → ∀ (i : Slots) (x : QBox i (D.Let L)), x.Good → f.w x ≤ b.weigh L i x)

include s dom

private lemma cube_lower {m : ℕ}
    (gain : ∀ (J : Slots), Fintype.card J = m →
      m * f.w p.P + 0.1 * Real.sqrt m ≤ f.w ((p.P.power J).concat (p.Q.power J)))
    (n : ℕ) (size : 2^n * Fintype.card L.idx = m)
    (h : Pair b p f L i x y) :
    0.02 * Fintype.card L.idx ≤ b.cube n L i x y := by
  induction n generalizing L i with
  | zero =>
    rw [pow_zero, one_mul] at size
    obtain ⟨_,_,a,c⟩ := h.iso
    have := h.ne
    have bound := gain (.of L.idx) size
    have e : 2 * (0.1 * Real.sqrt m)^2 = 0.02 * Fintype.card L.idx := by
      rw [mul_pow, Real.sq_sqrt (by positivity), size]; ring
    rw [← e]
    refine s.leaf (dom L h.mono i) h.gx h.gy (by positivity) ?_
    rw [← f.w_iso (a.concat c), h.wx, h.wy, add_self_div_two, size]
    exact bound
  | succ n ih =>
    have hc : Fintype.card (L ++ₗ L).idx = _ := Fintype.card_sum
    have size' : 2 ^ n * Fintype.card (L ++ₗ L).idx = m := by
      rw [hc, ← size, pow_succ]; ring
    have a := ih size' (h.prod h s)
    have c := ih size' (h.prod h.symm s)
    rw [hc, Nat.cast_add] at a c
    rw [Book.cube]
    linarith

public theorem lower (gain : p.Gain f) (eq : f.w p.P = b.weigh (.one t) p.i p.P)
    : 0.02 ≤ d (.one t) p.i p.P p.Q ^ 2 / 2 := by
  have hc : Fintype.card (one t).idx = 1 := by simp [one]
  have h : Pair b p f (.one t) p.i p.P p.Q := by
    refine ⟨
      p.good,
      p.good',
      by rw [hc, Nat.cast_one, one_mul, eq],
      ?_,
      fun _ => rfl,
      ⟨()⟩,
      ⟨_, _, p.P.iso_power_one Unit, p.Q.iso_power_one Unit⟩
    ⟩
    rw [Q, s.perm _ _ p.good, hc, Nat.cast_one, one_mul, eq]
  apply ge_of_tendsto (s.tends _ _ p.good p.good')
  have ht : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [ht.eventually gain] with n hn
  have := cube_lower s dom hn n (by rw [hc, mul_one]) h
  rwa [hc, Nat.cast_one, mul_one] at this

public theorem wins
    [SegmentAPI] {q : Request} (hw : p.Works q f) (eq : f.w p.P = b.weigh (.one t) p.i p.P)
    : Wins q (d (.one t)) := by
  intro H pt real hd
  let scene : Scene H (D.Let (.one t)) := ⟨pt⟩
  have r : scene.Renders p := by
    refine ⟨real, ?_⟩
    · have h := lower s dom hw.gain eq
      rw [← hd _ _ _ p.good p.good'] at h
      change 0.2 ≤ dist (pt _ p.P) (pt _ p.Q)
      nlinarith [dist_nonneg (x := pt _ p.P) (y := pt _ p.Q)]
  exact SegmentAPI.segment (hw.segment r)

end OAI.NumberTheory.BSD.RADCOM.Sep.Panel
