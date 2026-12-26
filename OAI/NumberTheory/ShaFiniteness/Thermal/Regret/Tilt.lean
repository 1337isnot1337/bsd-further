/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Regret.Cell

/-!
## Comparing adjacent scales via tilted regret

Double the root response scale (but keep endpoint responses fixed).
Bias the corresponding tests by shifting the threshold forward
on each cell by θ times that slot's score. Such shifts will be
implemented by shearing. Here we prove the two simultaneous upper
bounds on the sum of biased cells. The comparison from the smaller
scale is pointwise in slots. For the larger scale, cap the secant
by reading the score max(T, 2T - s) at the smaller scale. The gain
above T on a gate is exactly the premium for the strike s. The
argument uses monotonicity of the response in its input only.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame

private lemma walk {k : ℕ} (g : Fin k → Fin (k+1) → ℝ)
    (anti : ∀ j, Antitone (fun i => g i j)) (lo : ∀ i, g i 0 ≤ 0)
    (hi : ∀ i, 0 ≤ g i (Fin.last _)) :
    0 ≤ ∑ i, (g i i.succ - g i i.castSucc) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_sub_distrib, sub_nonneg, Fin.sum_univ_succ, Fin.sum_univ_castSucc
      (fun i : Fin (k+1) => g i i.succ), add_comm _ (∑ _, _)]
    exact add_le_add
      (Finset.sum_le_sum (fun i _ => anti _ Fin.castSucc_lt_succ.le))
      ((lo _).trans (hi _))

open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable
  {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}]
  {L : Type u} [RankLat L]
  {D : Input p ι L} (r : Frame D)
  (n : ℕ)
  {c : ℝ}

def tilted (c z : ℝ) (x : r.Tan) := ∑ j : D.Slot, r.cell n c 2 j (z + θ p * D.score j) x

lemma tilted_lower_scale (hc : 0 < c) (z x) :
    r.tilted n c z x ≤ r.Q n c 1 z x := by
  rw [tilted, ← sum_cell]
  refine Finset.sum_le_sum fun j _ => ?_
  have sub : ((r.pane n j).slice x).snd ≤ r.strike n none (D.score j) :=
    (r.pane_snd n j) ▸ inf_le_right
  rw [cell, cell, D.localZ_shift, d_Q, d_Q, one_mul c]
  have := θ_pos p
  linear_combination θ p * r.double_on n none hc (D.score j) ((r.pane n j).slice x) sub

private def raised (c s : ℝ) (x : r.Tan) :=
  𝔼 i, r.resp n (some i) c (shift (dil 2 (D.probe (some i))) (-s) ⊔ D.probe (some i)) x

private lemma raised_wall (hc : 0 < c) (s k) :
    r.raised n c s (r.wall n k) - r.voices n c (r.wall n k) =
      r.tails n c s (r.wall n k) := by
  rw [raised, voices, ← Finset.expect_sub_distrib, tails]
  refine avg_congr fun i => ?_
  let l := some i
  have cap := D.probe_cap l
  have lives := D.probe_lives l
  have rd := D.reads_X l
  have twice : D.Reads l (dil 2 (D.probe l)) (fun w => 2 * D.X w) := by
    refine ⟨(D.wit l).hs.flat.dil_mem rd.mem _, ?_⟩
    filter_upwards [rd.ae, (D.wit l).m.ae_dil rd.mem zero_le_two] with ω hx he
    rw [he, hx]
  rw [wall, r.resp_gate n l hc (((cap.dil 2).shift (-s)).sup cap)
    (((lives.dil 2).shift _).sup lives) (D.wall_mem _) ((twice.shift _).sup rd)
    (D.reads_wall l _), r.P_gate n l hc (D.wall_mem _) (D.reads_wall l _),
    r.tail_gate n l hc s (D.wall_mem _) (D.reads_wall l _), ← mul_sub, ← Read.sub]
  congr 1
  refine Read.congr _ fun w => ?_
  rw [← mul_sub, ← max_sub_sub_right]
  ring_nf

private lemma raised_dominates (hc : 0 < c) (s) (I : Seg r.Tan) :
    2 * I.d (r.voices n (2 * c)) - s * I.d (r.ν none) ≤ I.d (r.raised n c s) := by
  rw [d_voices, ← d_avg, Finset.mul_expect, Finset.mul_expect, ← Finset.expect_sub_distrib,
    Seg.d, raised, raised, ← Finset.expect_sub_distrib]
  refine avg_le fun i => ?_
  have cap := D.probe_cap (some i)
  have cp := (cap.dil 2).shift (-s)
  refine le_trans ?_ (r.resp_mono n _ hc cp (cp.sup cap) le_sup_left I)
  simp only [Seg.d, r.resp_shift n _ hc (cap.dil _), r.resp_dil n _ hc two_pos cap, P]
  exact le_of_eq (by ring)

private def gapFn (c s : ℝ) (x y : r.Tan) :=
  (r.raised n c s y - r.raised n c s (x ⊓ y)) -
  (r.voices n c y - r.voices n c (x ⊓ y))

private lemma gapFn_sum (hc : 0 < c) (z x) :
    0 ≤ ∑ j, (r.pane n j).d (r.gapFn n c (D.localZ 1 z j) x) := by
  refine walk (fun j k => r.gapFn n c (D.localZ 1 z j) x (r.wall n k)) ?_ ?_ ?_
  · intro k i j h
    refine sub_le_sub_right ?_ _
    simp only [raised, ← Finset.expect_sub_distrib]
    refine avg_le fun l => ?_
    have cap := D.probe_cap (some l)
    exact r.resp_mono n _ hc (((cap.dil 2).shift _).sup cap) (((cap.dil 2).shift _).sup cap)
      (sup_le_sup (monotone_shift _ (neg_le_neg (D.localZ_mono z h))) le_rfl)
      (Seg.mk inf_le_right)
  · intro j
    simp [gapFn]
  · intro j
    rw [gapFn, sub_nonneg]
    simp only [voices, raised, ← Finset.expect_sub_distrib]
    refine avg_le fun l => ?_
    have cap := D.probe_cap (some l)
    exact r.resp_mono n _ hc cap (((cap.dil 2).shift _).sup cap) le_sup_right
      (Seg.mk inf_le_right)

lemma tilted_upper_scale (hc : 0 < c) (z x) :
    r.tilted n c z x ≤ 2 * r.Q n (2*c) 1 z x := by
  have := ρ_pos p
  rw [tilted, ← sum_cell, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
  refine (mul_nonneg this.le (r.gapFn_sum n hc z x)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have g (s) : (r.pane n j).d (r.gapFn n c s x) =
      r.ribbon j s - ((r.pane n j).slice x).d (r.raised n c s) +
        ((r.pane n j).slice x).d (r.voices n c) := by
    rw [← r.pane_tails n hc]
    simp only [Seg.d, gapFn, Seg.slice, Seg.mk_fst, Seg.mk_snd, pane, ← r.raised_wall n hc]
    ring
  rw [g, cell, cell, d_Q, d_Q, one_mul (2 * c), D.localZ_shift]
  linear_combination ρ p * r.raised_dominates n hc (D.localZ 1 z j) ((r.pane n j).slice x) +
    ((r.pane n j).slice x).d (r.ν none) * D.localZ_eq 1 z j

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
