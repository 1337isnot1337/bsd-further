/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Sprigs
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Teeth
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Burin

/-!
# Uniformizers and base-curve parameters
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

variable {N : ℕ} [NeZero N] {K : Subfield ℂ}

lemma spot_uniformizer (hN : 3 ≤ N) (hK : HasRoots K N)
    {τ} {x : X} (hx : x ∈ based K) (hs : 1 < spot τ x) :
    ∃ t ∈ fiber N K, spot τ t = tint :=
  spot_uniformizer_of_unit ((apart_std hN).wired hK) (apart_std hN).tx_ne hx hs

lemma far_uniformizer (hN : 3 ≤ N) (hK : HasRoots K N) :
    ∃ t ∈ fiber N K, far t = (notch N)⁻¹ := by
  have h := apart_north hN
  have d := apart_std hN
  refine ⟨_, ratio_mem hK h.left h.right d, ?_⟩
  rw [far_ratio h d]
  simp [span2,both,north,east,spanZ_zero,spanZ_one hN]

lemma anchor_uniformizer (hN : 3 ≤ N) (hK : HasRoots K N)
    {a x} (hx : x ∈ based K) (hs : 1 < anchor a x) :
    ∃ t ∈ fiber N K, 0 < anchor a t ∧ anchor a t < 1 ∧
      ∀ f ∈ full N, f ≠ 0 → ∃ i : ℤ, anchor a f = anchor a t ^ i := by
  cases a with
  | none =>
      obtain ⟨t,ht,he⟩ := far_uniformizer hN hK
      refine ⟨t,ht,?_⟩
      rw [anchor, he, inv_pos]
      refine ⟨one_pos.trans (notch_gt N), inv_lt_one_of_one_lt₀ (notch_gt N),
        fun f hf hn => ?_⟩
      obtain ⟨i,hi⟩ := far_range hf hn
      exact ⟨-i, by rw [hi, zpow_neg, inv_zpow, inv_inv]⟩
  | some c =>
      rw [anchor] at hs ⊢
      obtain ⟨t,ht,he⟩ := spot_uniformizer hN hK hx hs
      exact ⟨t,ht, by rw [he]; exact ⟨tint_pos,tint_lt,fun _ _ hn => spot_range _ hn⟩⟩

lemma uniformizer {w} (hw : XPlace w) (hN : 3 ≤ N) (hK : HasRoots K N)
    (h : ∃ f ∈ fiber N K, 1 < w f) :
    ∃ t ∈ fiber N K, t ≠ 0 ∧ w t < 1 ∧
      ∀ f ∈ full N, f ≠ 0 → ∃ i : ℤ, w f = w t ^ i := by
  obtain ⟨x,hx,hs⟩ := h
  obtain ⟨z,γ,e⟩ := agree_anchor N hw
  rw [← not_le, e (mem_fiber.mp hx).1, not_le, turn_apply] at hs
  obtain ⟨u,hu,hp,hl,hr⟩ := anchor_uniformizer hN hK (mem_fiber.mp (sgAct_fiber hK hx γ)).2 hs
  let t := sgAct γ⁻¹ u
  have ht := sgAct_fiber hK hu γ⁻¹
  have tm : t ∈ full N := (mem_fiber.mp ht).1
  have he : turn (anchor z) γ t = anchor z u := by
    rw [turn_apply, show sgAct γ t = u by
      rw [show t = sgAct γ⁻¹ u from rfl, ← sgAct_mul, mul_inv_cancel, sgAct_one]]
  rw [← he] at hp hl
  refine ⟨t,ht,fun h => hp.ne' (by rw [h,map_zero]),(e.lt tm).mpr hl, fun f hf hn => ?_⟩
  obtain ⟨i,hi⟩ := hr _ (sgAct_full hf γ) ((map_ne_zero _).mpr hn)
  refine ⟨i, ?_⟩
  rw [← map_zpow₀, e.eq hf (zpow_mem tm _), map_zpow₀, he, turn_apply, hi]

end FieldChart

lemma Pedestal.nz {b : ℕ} (h : Pedestal b) : NeZero b := ⟨by have := h.large; omega⟩

open FieldChart OAI.NumberTheory.Transcendence.MixedTate.Elliptic

lemma haupt_edge {b} (hb : Pedestal b) : Edge b (haupt b) := by
  simpa only [map_zero, sub_zero] using Edge.tip (tip_zero hb)

namespace Edge

variable {b : ℕ} {t : X}

lemma mem_fiber (ht : Edge b t) (hb : Pedestal b) {K} (hK : HasRoots K b) :
    t ∈ fiber b K :=
  edge_mem hb ht hK

lemma ne_zero (ht : Edge b t) (hb : Pedestal b) : t ≠ 0 :=
  fun e => (edge_coord hb ht).transc (e.symm ▸ isAlgebraic_zero)

lemma unit (ht : Edge b t) (hb : Pedestal b) {w} (hw : XPlace w) (hc : ¬ Cusp w) :
    w t = 1 := by
  have h (x) (hx : Edge b x) : 1 ≤ w x :=
    not_lt.mp fun e => hc ((cusp_iff hb hw).mpr ⟨x, hx, e⟩)
  have hj : w (haupt b) = 1 := by
    have hi := h _ inv_haupt
    rw [map_inv₀, one_le_inv_iff₀] at hi
    exact hi.2.antisymm (h _ (haupt_edge hb))
  refine le_antisymm ?_ (h _ ht)
  rcases ht with rfl | ⟨c, _, rfl⟩
  · rw [map_inv₀, hj, inv_one]
  rw [sub_eq_add_neg]
  refine (hw.nonarch _ _).trans (max_le hj.le ?_)
  rw [w.map_neg]
  by_cases hn : c = 0
  · simp [hn]
  exact (hw.trivial _ hn).le

end Edge

lemma Horiz.to_fiber {N n : ℕ} {K} {f : X} (h : Horiz (full N) n f)
    (hN : 3 ≤ N) (hK : HasRoots K N) (hf : f ∈ based K) :
    Horiz (fiber N K) n f := by
  have : NeZero N := ⟨by omega⟩
  have hm := mem_fiber.mpr ⟨h.mem, hf⟩
  refine ⟨hm, h.ne, fun w hw => ?_⟩
  by_cases h₁ : w f = 1
  · exact ⟨1, one_mem _, by simpa only [one_pow, div_one]⟩
  have hn : ∃ x ∈ fiber N K, 1 < w x := by
    rcases lt_or_gt_of_ne h₁ with hh | hh
    · exact ⟨f⁻¹, inv_mem hm, by rw [map_inv₀, one_lt_inv₀ (w.pos h.ne)]; exact hh⟩
    exact ⟨f, hm, hh⟩
  obtain ⟨z, hz, hu⟩ := h.unit w hw
  by_cases hz₀ : z = 0
  · exact ⟨z, hz₀.symm ▸ zero_mem _, hu⟩
  obtain ⟨t, ht, _, _, hgen⟩ := uniformizer hw hN hK hn
  obtain ⟨i, hi⟩ := hgen z hz hz₀
  refine ⟨t ^ i, zpow_mem ht i, ?_⟩
  rw [map_div₀, map_pow] at hu ⊢
  rw [map_zpow₀, ← hi, hu]

lemma Edge.flake {b t} (ht : Edge b t) (hb : Pedestal b)
    {v q} (hv : Reduces v q) (hq : ¬ q.val ∣ b) : Flake v t where
  horiz _ := ht.unit hb
  vert a := (edge_safe hb hv hq ht a).1

end OAI.NumberTheory.RankCircuits.XL.Analytic
