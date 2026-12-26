/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Cut
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Extraction
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Energy

/- Adapted from `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing`. -/

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Geo
open Filter Topology Real OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks Fermion

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ}

variable {na : Bool} {k : ℝ} (p : QPrice S v na k)
open scoped Classical

lemma finite_cross (X Y R R' : Type) [Fintype X] [Fintype Y] [Fintype R] [Fintype R']
    (f : Cut v X Y R) (g : Cut v X Y R')
    (he : f.eval + g.eval ∘ flipY = tmul (wire X K) (wire Y K))
    (x y z w a b c d : S) {N t u r s : ℝ} (hN : 0 < N)
    (ht : 0 < t) (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (hX : t = vol X / N) (hY : u = vol Y / N)
    (hR : r = vol R / N) (hR' : s = vol R' / N) :
    p.dist x y * t + p.dist z w * u ≤
      max (charge p.dist x y z w a b t u r)
          (charge p.dist x y w z c d t u s) + p.width {x,y,z,w} * log 2 / N := by
  subst t u r s
  have aux {A : Type} (h : 0 < vol A / N) : Nonempty A := by
    by_contra! he
    simp [vol] at h
  have := aux ht
  have := aux hu
  have := aux hr
  have := aux hs
  have h := le_trans
    (p.val_add_le (s:={x,y,z,w}) (by simp) ?_ f.eval (g.eval ∘ flipY))
    (add_le_add_left (max_le_max (estimate p f x y z w a b) (estimate_flip p g x y z w c d)) _)
  rw [he, p.val_tmul, p.val_wire, p.val_wire, ← WithBot.coe_max] at h
  · rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
    simpa only [charge, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div,
      max_div_div_right hN.le] using div_le_div_of_nonneg_right h hN.le
  · refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    all_goals refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    all_goals exact (Layout.supp_atom ..).trans (by simp)

public theorem crossing
    (int : ∀ n : ℤ, v n ≤ 1) (x y z w : S)
    (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u) (hl : -(t ^ 2 + u ^ 2) < δ) (hr : δ < t ^ 2 + u ^ 2)
    (a b c d : S)
    : t * p.dist x y + u * p.dist z w
      ≤ max (charge p.dist x y z w a b t u √(t ^ 2 + u ^ 2 + δ))
        (charge p.dist x y w z c d t u √(t ^ 2 + u ^ 2 - δ)) := by
  let R := √(t ^ 2 + u ^ 2 + δ)
  let S := √(t ^ 2 + u ^ 2 - δ)
  have rp : 0 < R := sqrt_pos.mpr (by linarith)
  have sp : 0 < S := sqrt_pos.mpr (by linarith)
  have ee : R ^ 2 + S ^ 2 = 2 * (t ^ 2 + u ^ 2) := by
    unfold R S
    rw [sq_sqrt (by linarith), sq_sqrt (by linarith)]
    ring
  have lim (x : ℝ) : Tendsto (fun ε : ℝ => x + ε) (𝓝[>] 0) (𝓝 x) := by
    simpa using
      (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)
        from tendsto_id.mono_left nhdsWithin_le_nhds).const_add x
  unfold charge
  apply ge_of_tendsto (((lim R).mul_const (p.dist a b)).const_add _ |>.max
    (((lim S).mul_const (p.dist c d)).const_add _))
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  have hR : 0 < R + ε := by positivity
  have hS : 0 < S + ε := by positivity
  obtain ⟨H, E, T, W, htw, hx, hy, hp, hm⟩ := scaled ht hu hR hS (by nlinarith)
  rw [mul_comm t, mul_comm u, ← add_zero (max _ _)]
  apply le_of_tendsto_of_tendsto_of_frequently ((hx.const_mul _).add (hy.const_mul _))
    (((((hx.mul_const _).add (hy.mul_const _)).add (hp.mul_const _)).max
        (((hx.mul_const _).add (hy.mul_const _)).add (hm.mul_const _))).add
      (tendsto_const_nhds.div_atTop (a := p.width {x, y, z, w} * log 2) tendsto_id))
  refine htw.and_eventually (((hx.eventually_const_lt ht).and
    (hy.eventually_const_lt hu)).and (((hp.eventually_const_lt hR).and
      (hm.eventually_const_lt hS)).and (eventually_gt_atTop 0))) |>.mono ?_
  rintro n ⟨heq, ⟨hx, hy⟩, ⟨hp, hm⟩, hn⟩
  obtain ⟨F, hF⟩ := Compound.crossing_factors (H n) (E n) (T n) (W n) heq
  refine finite_cross p _ _ _ _
    ⟨
      fun i a k => F.plusLeft i a k,
      fun j b k => F.plusRight j b k,
      fun _ _ _ => int _,
      fun _ _ _ => int _
    ⟩
    ⟨
      fun i a k => F.minusLeft i a k,
      fun j b k => F.minusRight j b k,
      fun _ _ _ => int _,
      fun _ _ _ => int _
    ⟩
    ?_ x y z w a b c d hn hx hy hp hm ?_ ?_ ?_ ?_
  · funext ⟨⟨i, j⟩, r, s⟩
    by_cases he : r = s <;> by_cases he' : i = j
      <;> simpa [wire, Cut.eval, flipY, Factors.entry, he, he'] using
        congrArg (Int.cast : ℤ → K) (hF i j r s)
  all_goals rw [vol, Nat.card_eq_fintype_card, id_eq]

end OAI.NumberTheory.RankCircuits.Geo
