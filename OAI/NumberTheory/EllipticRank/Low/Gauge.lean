/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Low.Auction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

namespace Booth

variable (b : Booth) {a c : b.W}

theorem offered (u : b.C.Zone a) {v : b.C.Zone a} {x} (h : b.Bid v x) :
    b.ht u ≤ x + b.τ * rink u v :=
  let ⟨_,cheap,e,s⟩ := h
  (b.ht_le u cheap e).trans (add_le_add (Tune.clip_le_of (b.total_nonneg _) s) le_rfl)

theorem below (u : b.C.Zone a) : b.ht u < b.limit a := by
  have bot : b.Bid (⊥ : b.C.Zone a) 0 := ⟨_,b.s.spool.cheap_bot,Screens.bot, by
    rw [total_bot]; exact b.t.zero⟩
  apply (b.offered u bot).trans_lt
  rw [zero_add,rink,Zone.leak_bot,Zone.bot_leak,add_zero]
  exact (mul_le_mul_of_nonneg_left (Zone.dim_mono (Spool.roof_all u))
    b.τ_nonneg).trans_lt (lt_add_of_pos_right _ zero_lt_one)

theorem minimum (u : b.C.Zone a) :
    ∃ v x, b.Bid v x ∧ b.ht u = x + b.τ * rink u v := by
  obtain ⟨V,v,cheap,e,w⟩ := b.sold u
  have h : b.cost V < b.limit _ :=
    (le_add_of_nonneg_right (mul_nonneg b.τ_nonneg (rink_nonneg u v))).trans_lt
      (w.ge.trans_lt (b.below u))
  exact ⟨v, b.cost V, ⟨V,cheap,e,Tune.clip_span (b.total_nonneg _) h⟩,w⟩

theorem ht_weight : IsWeight (@b.ht) where
  isLegal := b.legal_ht
  nonneg U := by
    obtain ⟨_,_,k,e⟩ := b.minimum U
    rw [e]; exact add_nonneg (b.bid_nonneg k) (mul_nonneg b.τ_nonneg (rink_nonneg ..))
  prod_le U V := by
    obtain ⟨_,_,k,e⟩ := b.minimum U
    obtain ⟨_,_,j,d⟩ := b.minimum V
    obtain ⟨_,t,w⟩ := b.bid_prod k j
    apply (b.offered _ t).trans
    rw [e,d,rink_prod]
    linarith
  grade U f := by
    obtain ⟨V,_,k,e⟩ := b.minimum U
    obtain ⟨_,_,h,g,le,-⟩ := b.bid_grade f k
    rw [e]
    apply (add_le_add (b.offered _ h) (b.offered _ g)).trans
    linarith [mul_le_mul_of_nonneg_left (rink_grade U V f) b.τ_nonneg]

theorem ht_grade (μ : b.L.R) (m : b.pct ≤ μ) (n : factor b.bar ≤ μ * b.τ)
    (U : b.C.Zone a) (f : b.reel.sig.Arr a c) :
    b.ht (U.ker f) + b.ht (U.image f) + back b.bar U f ≤ (1+μ)*b.ht U := by
  obtain ⟨V,x,k,e⟩ := b.minimum U
  obtain ⟨_,_,h,g,-,le⟩ := b.bid_grade f k
  rw [e]
  apply (add_le_add (add_le_add (b.offered _ h) (b.offered _ g)) (back_lip b.bar U V f)).trans
  linarith [mul_le_mul_of_nonneg_left (rink_grade U V f) b.τ_nonneg,
    mul_le_mul_of_nonneg_right m (b.bid_nonneg k), mul_le_mul_of_nonneg_right n (rink_nonneg U V)]

theorem ht_change (U V : b.C.Zone a) : b.ht U ≤ b.ht V + b.τ * rink U V := by
  obtain ⟨W,_,k,e⟩ := b.minimum V
  rw [e]
  apply (b.offered U k).trans
  linarith [mul_le_mul_of_nonneg_left (rink_tri U V W) b.τ_nonneg]

abbrev gauge : QGauge b.L b.P b.labels b.d b.reel.sig where
  toQBar := b.bar
  δ := max b.pct (b.L.res b.L.v)⁻¹
  δ_nonneg := b.pct_nonneg.trans (le_max_left ..)
  lip := b.τ
  lip_nonneg := b.τ_nonneg
  ht := b.ht
  ht_isWeight := b.ht_weight
  ht_change := b.ht_change
  ht_grade := b.ht_grade _ (le_max_left ..) (by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) b.τ_nonneg)
    rw [τ,mul_comm (factor _),← mul_assoc,inv_mul_cancel₀ b.v_pos.ne',one_mul])

theorem ht_vs (U : Film b.cold a) (hU : b.s.spool.Cheap U)
    {u : b.C.Zone a} (e : Screens U u) :
    (b.gauge.ht u).val ≤ₐ[b.L.v] (b.total U / b.t.unit).val := by
  have h := b.ht_le u hU e
  rw [ask,rink_self,mul_zero,add_zero] at h
  exact le_trans' h (Tune.clip_le (b.total_nonneg _))
where
  le_trans' {x y : b.L.R} {z : ℝˢ} (h : x ≤ y)
      (k : y.val ≤ₐ[b.L.v] z) : x.val ≤ₐ[b.L.v] z := by rtrop

end Booth
