/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Cusp

/-!
# Capacity relation and self-improvement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open PowerSeries _root_.OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

namespace Pack

variable {p : Pack} {v w d : ℕ}

open Gauge

lemma low_order {g : Gauge} {f : ZSer} {h n k : ℕ}
    (fit : g.Fits h) (ha : g.Anchor h) (bd : w ≤ tab h)
    (ps : p.s ⊆ cube (side h)) (hc : ∀ x ∈ p.s, |p.c x| ≤ 2 ^ side h)
    (hf : order f = ↑n)
    (hw : p.Homog v w) (hm : boost h ^ 3 ≤ n) (hk : ∀ x ∈ p.s, x.l ≤ k) :
    order (p.eval f) < ↑(boost h ^ 3 + k * n : ℕ) := by
  obtain ⟨x,hx,mn⟩ := Finset.exists_min_image p.s Quad.l p.ne
  let d := x.l
  let q := p.restrict (p.s.filter (fun y => y.l = d)) (Finset.filter_subset ..)
    ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  have sub : q.s ⊆ p.s := Finset.filter_subset ..
  have hd : ∀ y ∈ q.s, y.l = d := fun _ hy => (Finset.mem_filter.mp hy).2
  have qhom : q.Homog v w := fun y hy => hw y (sub hy)
  have lt := fixed_order_bound fit ha qhom bd (sub.trans ps) (fun y hy => hc y (sub hy)) hd
  let m := (order (q.eval 1)).toNat
  have om : order (q.eval 1) = ↑m :=
    (coe_toNat_order (fixed_eval_one_ne qhom hd)).symm
  rw [om,ENat.natCast_lt_natCast] at lt
  have oq : order (q.eval f) = ↑(m+d*n) := by
    rw [q.factor f d hd, order_mul, om, order_pow, hf, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
  refine lt_of_le_of_lt (order_le (m+d*n) ?_) (ENat.natCast_lt_natCast.mpr
    (Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right n (hk x hx))))
  have lead := (order_eq_nat.mp oq).1
  rw [eval,map_sum] at lead ⊢
  rw [← Finset.sum_subset sub]
  · exact lead
  intro y hy hn
  have hd' : d < y.l := (mn y hy).lt_of_ne
    (fun e => hn (Finset.mem_filter.mpr ⟨hy,e.symm⟩))
  apply coeff_of_lt_order
  rw [term,Quad.term,← mul_assoc,order_mul,order_pow,hf,nsmul_eq_mul,← Nat.cast_mul]
  exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by
    have := Nat.mul_le_mul_right n hd'
    rw [Nat.succ_mul] at this
    omega)) le_add_self

end Pack

namespace Gauge

variable {g : Gauge} {h v : ℕ} {f : ZSer}

lemma tentative (fit : g.Fits h) (ha : g.Anchor h) (hf : g.Price v f h) :
    ∃ (w : ℕ) (p : Pack), p.Homog v w ∧ w ≤ tab h ∧ p.s ⊆ cube (side h) ∧
      (∀ x ∈ p.s, |p.c x| ≤ 2 ^ side h) ∧
      g.Price w (p.eval f) (boost h) ∧ ↑(testTo h) ≤ order (p.eval f) := by
  let s := cube (side h)
  have term (x : Quad) (hx : x ∈ s) : g.Price (x.wt v) (x.term f) (tab h) :=
    term_price ha hf hx
  obtain ⟨c,hc,⟨x,hx,nx⟩,low⟩ :=
    g.sparse_relation s (Quad.wt v) (Quad.term f) term (side h)
      (n := testTo h) (m := h^23)
      (by simpa [s,card_cube] using fit.small)
      (by simpa [s,card_cube] using fit.many)
  let w := x.wt v
  let t := s.filter (fun y => y.wt v = w)
  let p : Pack := ⟨t.filter (fun y => c y ≠ 0), c,
    ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,rfl⟩, nx⟩⟩,
    fun _ hy => (Finset.mem_filter.mp hy).2⟩
  have st : p.s ⊆ t := Finset.filter_subset ..
  have sub : p.s ⊆ s := st.trans (Finset.filter_subset ..)
  have hw : p.Homog v w := fun y hy => (Finset.mem_filter.mp (st hy)).2
  have le : w ≤ tab h := (term x hx).le
  refine ⟨w, p, hw, le, sub, fun y hy => hc y (sub hy), ?_, ?_⟩
  · have card := (Finset.card_le_card sub).trans (show s.card ≤ 2^h by
      simpa [s,card_cube] using fit.bits)
    refine (Price.sum card (p.term f) (by omega) (fun y hy => ?_)).mono fit.cost.le
    rw [← hw y hy]
    exact (term y (sub hy)).smul (hc y (sub hy))
  · apply nat_le_order
    intro j hj
    rw [Pack.eval,map_sum,Finset.sum_subset st]
    · simpa [Pack.term, ← zsmul_eq_mul, p] using low w j hj
    · intro y hy hn
      have z : p.c y = 0 := not_not.mp fun e => hn (Finset.mem_filter.mpr ⟨hy,e⟩)
      simp [Pack.term,z]

lemma push_cutoff (fit : g.Fits h) (ha : g.Anchor h) (hf : g.Price v f h)
    (hi : ↑(cutoff h) ≤ order f) :
    ↑(cutoff (h+1)) ≤ order f := by
  by_contra! hn
  let n := (order f).toNat
  have e : order f = ↑n := (ENat.natCast_toNat (ne_top_of_lt hn)).symm
  rw [e,ENat.natCast_le_natCast] at hi
  rw [e,ENat.natCast_lt_natCast] at hn
  obtain ⟨w, p, hw, le, sub, hc, -, low⟩ := tentative fit ha hf
  have lt := Pack.low_order fit ha le sub hc e hw (fit.mult.le.trans hi)
    (fun _ hx => (cube_lt (sub hx)).2.2.2.le)
  exact low.not_gt (lt.trans (ENat.natCast_lt_natCast.mpr
    ((Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hn.le)).trans_lt fit.room)))

lemma cutoff_zero (fit : ∀ d ≥ h, g.Fits d) (ha : g.Anchor h) (hf : g.Price v f h)
    (hi : ↑(cutoff h) ≤ order f) : f = 0 := by
  have all d (hd : h ≤ d) : ↑(cutoff d) ≤ order f := by
    induction d, hd using Nat.le_induction with
    | base => exact hi
    | succ d hd ih => exact push_cutoff (fit d hd) (ha.mono hd) (hf.mono hd) ih
  ext n
  rw [map_zero]
  exact coeff_of_lt_order _ (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr
    ((show n < h+n+1 by omega).trans_le (Nat.le_self_pow (by decide) _)))
    (all (h+n+1) (by omega)))

open Filter

theorem capacity (ha : g.Anchor h) {d : ℕ} (hf : g.Price v f d)
    : ∃ (w : ℕ) (p : Pack), p.Homog v w ∧ p.Irred f := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp g.fits
  let n := r + h + d
  have nr : r ≤ n := by unfold n; omega
  have a : g.Anchor n := ha.mono (by unfold n; omega)
  obtain ⟨w, p, hw, -, -, -, price, low⟩ := tentative (hr n nr) a (hf.mono (by unfold n; omega))
  have nb : n ≤ boost n := Nat.le_self_pow (by decide) _
  have z := cutoff_zero (fun _ h => hr _ (nr.trans (nb.trans h))) (a.mono nb) price low
  obtain ⟨q, sub, irr⟩ := Pack.extract z
  exact ⟨w, q, fun x hx => hw x (sub hx), irr⟩

end Gauge
end OAI.NumberTheory.RankCircuits.XL.Quasi
