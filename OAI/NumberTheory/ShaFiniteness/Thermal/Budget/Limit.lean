/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import OAI.NumberTheory.EllipticRank.Housing.MCash
public import OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Minimum

/-!
## Passing the multiscale budget to the tangent

On the bounded threshold window, choose a threshold in each bin where
the absolute error between excess and minimum regret is at least its
average. These thresholds converge along the ultrafilter by compactness.
The error there tends to zero, giving convergence of the integrals and
small budgets for guessing and for regret at each dyadic scale and probe.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open MeasureTheory
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (r : Frame D) (n : ℕ)

/-- Integrated regret on the window. -/
def bill (c : ℝ) := ∫ z in Set.Icc (-(2*M p)) (2*M p), r.q n c z

lemma bill_nn {c} (hc : 0 < c) : 0 ≤ r.bill n c :=
  integral_nonneg (r.q_nn n hc)

lemma lim_gain {c} (hc : 0 < c) :
    Tendsto (fun b => b.gain n (b.t*c)) r.u (𝓝 (r.baseline + K p * r.bill n c)) := by
  refine (r.lim_free hc).add (Tendsto.const_mul _ ?_)
  let s := Set.Icc (-(2*M p)) (2*M p)
  have fin : volume s ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have pos : volume s ≠ 0 := by
    unfold s
    rw [Real.volume_Icc]
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    linarith [M_pos p]
  have hi (b : Bin D) : IntegrableOn (b.excess n (b.t*c)) s :=
    (b.excess_int n (mul_pos b.pos hc)).integrableOn
  have hq : IntegrableOn (r.q n c) s :=
    (r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc
  -- One sample bounds the mean absolute error in each bin.
  choose z hz bound using fun b => exists_setAverage_le pos fin (Integrable.norm ((hi b).sub hq))
  obtain ⟨t, ht⟩ := converges_bounded (u := r.ultra) (f := z)
    (a := -(2 * M p)) (b := 2 * M p) (.of_forall hz)
  have err := (r.lim_excess n hc ht).sub (((r.q_cont n hc).tendsto t).comp ht)
  have limit := err.norm.const_mul (volume.real s)
  rw [sub_self, norm_zero, mul_zero] at limit
  apply tendsto_sub_nhds_zero_iff.mp
  refine squeeze_zero_norm (fun b => ?_) limit
  rw [bill, ← integral_sub (hi b) hq]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← measure_smul_setAverage _ fin, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (bound b) measureReal_nonneg

theorem bill_budget :
    ∀ᶠ b in r.u,
      K p * (𝔼 k : Scales p, r.bill n (scale k)) + b.aux b.I ≤ 5 * δ p := by
  have step (c) (hc : 0 < c) :
      ∀ᶠ b in r.u, (1/2 - 2*δ p) + K p * r.bill n c ≤
        ((b.test n (b.t*c)).value b.I - b.X.game.value b.I) / (b.t*c)^2 := by
    have h : Tendsto (fun b => b.t^3) r.u (𝓝 0) := by simpa using r.lim.pow 3
    filter_upwards [
      (r.lim_gain n hc).eventually (le_mem_nhds (add_lt_add_left
        (show 1/2 - 2*δ p < r.baseline by linarith [r.baseline_ge, δ_pos p]) _)),
      h.eventually (ge_mem_nhds (mul_pos hc (M_pos p)))]
      with b hb ht
    refine hb.trans (b.gain_le n (mul_pos b.pos hc) ?_)
    rw [mul_assoc, show b.t^4 = b.t * b.t^3 by ring]
    exact mul_le_mul_of_nonneg_left ht b.pos.le
  filter_upwards [eventually_all.mpr (fun k : Scales p => step _ (scale_pos k))]
    with b hb
  have e := (add_le_add_left (avg_le hb) (b.aux b.I)).trans_lt (b.pays n)
  have := δ_pos p
  replace e := e.trans_le (mul_le_of_le_one_right (by positivity) b.value_le)
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at e
  linarith

lemma aux_small : ∀ᶠ b in r.u, b.aux b.I ≤ 5 * δ p :=
  (r.bill_budget 0).mono fun _ hb => le_of_add_le_of_nonneg_right hb
    (mul_nonneg (K_pos p).le (avg_nn fun k => r.bill_nn _ (scale_pos k)))

lemma bill_small (k : Scales p) : r.bill n (scale k) ≤ 1 / p.P^850 := by
  obtain ⟨b,hb⟩ := (r.bill_budget n).exists
  have h := (le_div_iff₀' (K_pos p)).mpr
    (le_of_add_le_of_nonneg_left hb (b.budget.nn _))
  refine (single_le_avg (fun i : Scales p => r.bill_nn n (scale_pos i)) k).trans
    ((mul_le_mul_of_nonneg_left h (N_pos _).le).trans ?_)
  simp only [N, Scales, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  -- `steps + 1 ≤ 2 * P ^ 110`, `K ≥ 1 / θ = P ^ 80` and `δ = 1 / P ^ 1000`.
  have hK : p.P ^ 80 ≤ K p := by
    have := one_div_pos.mpr (ρ_pos p)
    unfold K θ; rw [one_div_one_div]; linarith
  mcash only [thermal_size p, steps_le p, hK] unfold [δ]

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
