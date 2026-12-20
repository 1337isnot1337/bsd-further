/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Arithmetic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.HW

open Filter
open scoped Topology

variable {E : WeierstrassCurve ℚ} {L L' Λ : ℂ → ℂ}

private theorem logDeriv_congr {z : ℂ} (h : L =ᶠ[𝓝 z] L') : logDeriv L z = logDeriv L' z := by
  simp [logDeriv, h.deriv_eq, h.self_of_nhds]

theorem halfOpen (c : ℝ) : IsOpen {s : ℂ | c < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem halfConvex (c : ℝ) : Convex ℝ {s : ℂ | c < s.re} :=
  convex_halfSpace_gt Complex.reCLM.isLinear c

private theorem le_order_of_estimate {r a : ℕ} (h : IsLFunction E L) (ha : analyticOrderAt L 1 = a) :
    Estimate L r → r ≤ a := by
  obtain ⟨g, hg, hne, he⟩ := (h.1.analyticAt 1).analyticOrderAt_eq_natCast.mp ha
  have ht : Tendsto (fun x : ℝ => 1 + (x : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((show ContinuousAt (fun x : ℝ => 1 + (x : ℂ)) 0 by fun_prop).tendsto)
  have ht' : Tendsto (fun x : ℝ => (a : ℂ) + x * logDeriv g (1 + x)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    simpa [logDeriv] using tendsto_const_nhds (x := (a:ℂ)) |>.add
      ((tendsto_nhdsWithin_of_tendsto_nhds (Complex.continuous_ofReal.tendsto 0)).mul
       ((hg.deriv.div hg hne).continuousAt.tendsto.comp ht))

  have hmain : Tendsto (fun x : ℝ => (x : ℂ) * logDeriv L (1 + x)) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
    refine ht'.congr' ?_
    filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_eventually_nhds.mpr he),
      ht.eventually hg.eventually_analyticAt, ht.eventually (hg.continuousAt.eventually_ne hne)]
      with x hx e d n
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show 0 < x from hx).ne'
    have hpow : ((1+(x:ℂ))-1) ^ a ≠ 0 := by simpa using pow_ne_zero a hx0
    simp only [smul_eq_mul] at e
    rw [logDeriv_congr e, logDeriv_fun_mul (f := fun z : ℂ => (z-1)^a) _ hpow n (by fun_prop) d.differentiableAt,
      logDeriv_fun_pow (by fun_prop)]
    simp [logDeriv]
    field_simp
  have hr : Tendsto (fun x : ℝ => x * (logDeriv L (1+x)).re) (𝓝[>] 0) (𝓝 (a : ℝ)) := by
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hmain
  intro hL
  have : (r : ℝ) ≤ a := le_of_forall_lt_imp_le_of_dense
    (fun c hc => ge_of_tendsto hr (hL c hc |>.mono fun _ hx => hx.le))
  exact_mod_cast this

theorem IsCompletion.zero_iff (h : IsCompletion E L Λ) {s : ℂ} (hs : 0 < s.re) :
    Λ s = 0 ↔ L s = 0 := by
  obtain ⟨N,hN,e⟩ := h.2.2.1
  rw [e s hs, mul_eq_zero, or_iff_right]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))]
  exact mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (Complex.Gamma_ne_zero_of_re_pos hs)

/-- Apply the estimates to the same L-function used for the rank and zero bounds. -/
theorem bounds_of_estimates
    (h : ∀ L, IsLFunction E L → ∀ r : ℕ, (r : Cardinal) ≤ pointRank E →
      (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧ Estimate L r) :
    RankBound E ∧ EllipticRH E := by
  have nonzero {L} (hL : IsLFunction E L) := (h L hL 0 (by simp)).1
  constructor
  · intro L hL
    have htop : analyticOrderAt L 1 ≠ ⊤ := by
      intro ht
      have e : L = fun _ => 0 := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hL.1.analyticAt z)
        (fun _ _ => analyticAt_const) (analyticOrderAt_eq_top.mp ht)
      exact nonzero hL 2 (by norm_num) (by rw [e])
    obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp htop
    refine ⟨a, ha.symm, ?_⟩
    by_contra! hlt
    obtain ⟨-,he⟩ := h L hL (a+1) (by
      simpa [Cardinal.succ_natCast] using Order.succ_le_of_lt hlt)
    exact (Nat.not_succ_le_self _) (le_order_of_estimate hL ha.symm he)
  · intro L Λ hcomp s hs
    have hnot {z : ℂ} (hz : 1 < z.re) : Λ z ≠ 0 := fun he =>
      nonzero hcomp.1 z hz ((hcomp.zero_iff (by linarith)).mp he)
    rcases lt_trichotomy s.re 1 with hlt|he|hgt
    · obtain ⟨w,-,e⟩ := hcomp.2.2.2
      exact False.elim (hnot (z := 2-s) (by simp; linarith) (by rw [e, hs, mul_zero]))
    · exact he
    · exact (hnot hgt hs).elim

end OAI.NumberTheory.RankCircuits.HW
