/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Wind
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Double
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Drift
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Hit

/-!
# Day convex movement and extrapolation

Factor ward estimates as
* convexity of the three affine paths (at the given Day samples);
* Dawn bounds on c and hit paths by center stamps.
-/

public section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

private lemma fade {f : ℝ → EReal} (h : ConvexTab f) {k} (hk : k ∈ Set.Ioc (0:ℝ) 1)
    (B : ℝ) (hi : ∀ t > 0, f t ≤ f k + B) :
    f 1 ≤ f k := by
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hlt
  apply hb'.not_ge
  have ht : Tendsto (fun s : ℝ => (↑(b + s*B) : EReal)) (𝓝[>] 0) (𝓝 b) := by
    apply EReal.tendsto_coe.mpr
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) _).mul_const B).const_add b
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  let t := k + (1-k)/s
  have ht : 0 < t := add_pos_of_pos_of_nonneg hk.1 (div_nonneg (by linarith [hk.2]) hs.1.le)
  have hti : f t ≤ ↑(b+B) := by
    rw [EReal.coe_add]
    exact (hi t ht).trans (add_le_add hb.le le_rfl)
  convert h.le hb.le hti hs using 1
  · congr 1
    dsimp [t]
    field_simp [hs.1.ne']
    ring
  · congr 1
    ring

private lemma fade_day [Finite ξ] (g : Day D.S p) (x : ℝ → Pouch D p ξ)
    (move : ∀ z, ConvexTab fun t => tab g (z + x t))
    {k} (hk : k ∈ Set.Ioc (0:ℝ) 1) (B : ℝ)
    (hi : ∀ t > 0, x t ≤ x k + cash B) :
    Discount g (x 1) (x k) where
  le z := fade (move z) hk B fun t ht => by
    rw [← tab_cash, add_assoc]
    exact (tab g).monotone (add_le_add_right (hi t ht) _)

private lemma thump_ctrl (v : FinPlace F) {q : Charge.Card F} (hq : q.Good)
    (x : ξ → q.X) (o d : Base) (hd : ‖d‖ = q.H) {t : ℝ} (ht : 0 < t) :
    badge D v.1 ((1:ℝ) • o) x ≤ thump D v q x o d 1 t ∧
    thump D v q x o d 1 t ≤ badge D v.1 ((1:ℝ) • o) x + cash (1 * q.Δ) := by
  have h : Scene.Step (D.a.site ((1:ℝ) • (o + t • d))) (D.a.site ((1:ℝ) • o)) (1*t*q.H) := by
    rw [← hd, ← Play.hit_dist zero_le_one ht.le o]
    exact .apt ..
  simpa only [thump, punch, ← stash_stamp, ← stash_cash, ← map_add, stash_le]
    using hq.dusk_ctrl v x (mul_nonneg zero_le_one ht.le) zero_le_one h

private lemma double_ctrl (D : Deck) (p : Nat.Primes) [Finite ξ] [Nonempty ξ]
    [Finite β] [Nonempty β] (o d e : Base) (x : ξ → β) (k : ℝ) :
    ∃ B, ∀ t : ℝ, 0 < t →
      double D p o d e x 1 t ≤ double D p o d e x 1 k + cash B := by
  let a := dist ((1:ℝ) • (o + k • d)) o * Real.log (Nat.card (Set.range x))
  refine ⟨1 * k * Play.bias β d e + a, fun t ht => le_trans (b := badge D p o x) ?_ ?_⟩
  · rw [← Function.id_comp x, ← grab_double, ← grab_badge]
    exact (grab x).monotone' (double_le_badge D p β o d e ht)
  · rw [double, add_assoc (_+_), ← map_add, neg_add_cancel_left]
    exact (badge_move _ _ x).trans
      (add_le_add (le_add_of_nonneg_right Token.nonneg) le_rfl)

/-- The moving estimates hold on every sampled day. -/
theorem ward (G : Gala c) (v : Tape.Local F A) (j) : Ward v.val (G.day v j) where
  stamps := (weather G v j).stamps
  double_price ξ := tab_double _ _ ξ (G.day v j)
  double_cut o d e x k hk := by
    obtain ⟨B, h⟩ := double_ctrl c.deck v.val.1 o d e x k
    exact fade_day _ _ ((weather G v j).move_double o d e x) hk B h
  thump_cut {ξ} _ _ {q} hq x o d hd k hk :=
    fade_day _ _ ((weather G v j).move_thump q x o d) hk _ fun t ht =>
      (thump_ctrl v.val hq x o d hd ht).2.trans
        (add_le_add (thump_ctrl v.val hq x o d hd hk.1).1 le_rfl)

end OAI.NumberTheory.BSD.RADCOM.CT
