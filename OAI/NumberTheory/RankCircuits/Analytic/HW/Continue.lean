/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Radial
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Table

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.HW

open Filter Set Window DirSeries
open scoped Topology

/-- Continue the differential equation, avoiding division by L at a possible zero.
An analytic solution nonzero at 1 cannot have an isolated zero of positive order. -/
private lemma continue_log {F G : ℂ → ℂ} (d : Differentiable ℂ F)
    (g : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ G z)
    (right : ∀ z : ℂ, 1/2 < z.re → F z ≠ 0 ∧ logDeriv F z = G z)
    (s : ℂ) (hs : 0 < s.re) : F s ≠ 0 ∧ logDeriv F s = G s := by
  let U := {z : ℂ | 0 < z.re}
  have hg : AnalyticOnNhd ℂ G U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (g z hz).differentiableWithinAt) (half_open _)
  have eq : EqOn (deriv F) (G * F) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ => (d.analyticAt z).deriv) (fun z hz => (hg z hz).mul (d.analyticAt z))
      (half_conn 0) (show (1:ℂ) ∈ U by simp [U]) ?_
    filter_upwards [(half_open (1/2)).mem_nhds (show 1/2 < (1:ℂ).re by norm_num)] with z hz
    exact (div_eq_iff (right z hz).1).mp (right z hz).2
  have n : F s ≠ 0 := by
    intro hz
    have ht : analyticOrderAt F s ≠ ⊤ := by
      rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ d.analyticAt]
      exact fun e => (right 1 (by norm_num)).1 (congrFun e 1)
    have h : analyticOrderAt (deriv F) s + 1 = analyticOrderAt F s := by
      simpa [hz] using (d.analyticAt s).analyticOrderAt_deriv_add_one
    rw [analyticOrderAt_congr (eq.eventuallyEq_of_mem ((half_open _).mem_nhds hs)),
      analyticOrderAt_mul (hg s hs) (d.analyticAt s)] at h
    obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp ht
    rw [← hk] at h
    have q : (k : ℕ∞) + 1 ≤ k := (add_le_add_left (le_add_self) _).trans h.le
    exact (Nat.not_succ_le_self k) (by exact_mod_cast q)
  exact ⟨n, (div_eq_iff n).mpr (eq hs)⟩

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ} {r : ℕ} {E : WeierstrassCurve ℚ}

theorem continue_kernel {T : Table} {L : ℂ → ℂ} (hL : Differentiable ℂ L)
    (hlog : ∀ s : ℂ, 1/2 < s.re → L (s+1) ≠ 0 ∧ logDeriv L (s+1) = -T.tone s)
    (hS : Sᶜ.Finite) (hky : boundedKernel (K S θ))
    (hn : ∀ i : PPIdx, i.1 ∈ S → T.a (inc i) = 2 * Real.cos (ppAngle θ i)) :
    ∀ s : ℂ, 0 < s.re → L (s+1) ≠ 0 ∧
      logDeriv L (s+1) = -(T.hi S).tone s - xlap (K S θ) s / moment s := by
  let Z (s : ℂ) := -(T.hi S).tone s
  let G (s : ℂ) := Z s - xlap (K S θ) s / moment s
  have hd (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ G s :=
    (T.hi_tone_diff S hS hs.le).neg.sub
      ((xlap_diff (continuous_K _ _) hky hs).div (moment_regular hs).2 (moment_regular hs).1)
  have he (s : ℂ) (hs : 0 < s.re) : L (s+1) ≠ 0 ∧ logDeriv L (s+1) = G s := by
    have eq (s : ℂ) : logDeriv (fun z => L (z+1)) s = logDeriv L (s+1) := by
      rw [logDeriv_apply, deriv_comp_add_const, logDeriv_apply]
    rw [← eq]
    refine continue_log (hL.comp (differentiable_id.add_const _)) hd (fun z hz => ?_) s hs
    refine ⟨(hlog z hz).1, ?_⟩
    change logDeriv (fun z => L (z+1)) z = G z
    unfold G Z
    rw [eq, (hlog z hz).2, K, T.ker_lap S _ hn hz,
      mul_div_cancel_right₀ _ (moment_regular (by linarith)).1, ← T.tone_split S hz]
    ring
  exact he

theorem continued_scores {T : Table} {L : ℂ → ℂ} (hL : IsLFunction E L)
    (hlog : ∀ s : ℂ, 1/2 < s.re → L (s+1) ≠ 0 ∧ logDeriv L (s+1) = -T.tone s)
    (hS : Sᶜ.Finite) (hky : RadialScores S θ r)
    (hn : ∀ i : PPIdx, i.1 ∈ S → T.a (inc i) = 2 * Real.cos (ppAngle θ i)) :
    Estimate L r := by
  let Z (s : ℂ) := -(T.hi S).tone s
  let G (s : ℂ) := Z s - xlap (K S θ) s / moment s
  have he (s : ℂ) (hs : 0 < s.re) : L (s+1) ≠ 0 ∧ logDeriv L (s+1) = G s :=
    continue_kernel hL.1 hlog hS hky.bound_K hn s hs
  have hz : ContinuousAt Z 0 := (T.hi_tone_diff S hS (by simp)).neg.continuousAt
  intro c hc
  obtain ⟨d,hcd,hdr⟩ := exists_between hc
  have hc' : ContinuousAt (fun x : ℝ => (c-x*(Z x).re)*momentR x) 0 := by
    refine (continuousAt_const.sub (continuousAt_id.mul ?_)).mul momentR_cont.continuousAt
    exact Complex.continuous_re.continuousAt.comp
      ((show ContinuousAt Z ((0:ℝ):ℂ) by simpa).comp Complex.continuous_ofReal.continuousAt)

  have hw : 0 < width^2 := pow_pos width_pos _
  have hlim : ∀ᶠ x : ℝ in 𝓝[>] 0, (c-x*(Z x).re)*momentR x < d*width^2 :=
    hc'.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by
      simpa [momentR_zero] using mul_lt_mul_of_pos_right hcd hw))
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < momentR x :=
    (momentR_cont.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (momentR_zero.symm ▸ hw))
  filter_upwards [hlim, hpos, hky.lap_K d hdr, self_mem_nhdsWithin] with x hx hp hk hx0
  have e : logDeriv L (1+x) = Z x - ((lap (K S θ) x / momentR x : ℝ) : ℂ) := by
    rw [add_comm (1:ℂ), (he x hx0).2]
    unfold G
    rw [xlap_real, moment_real, Complex.ofReal_div]
  rw [e, Complex.sub_re, Complex.ofReal_re, mul_sub, ← mul_div_assoc,
    lt_sub_comm, div_lt_iff₀ hp]
  cash only [hk,hx]

end OAI.NumberTheory.RankCircuits.HW
