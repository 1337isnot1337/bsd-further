/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.LP.Seed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real Filter
namespace Coarse

variable {C y t M X K : ℝ} {R : Region}

/-- To spend at most `a * C * t`, bound both error terms by `u`
and check the budget after factoring out `C`. -/
lemma step (a : ℝ) (law : Hard R M C (fun g => C * (t + g))) (hC : 1 ≤ C)
    {x d g u : ℝ} (r : Reach R x d) (hg : C ≤ g) (hd : 0 ≤ d)
    (he : exp (-g) ≤ u) (hm : M⁻¹ ≤ u)
    (budget : g ^ 4 * (d + 2 * u) + t + g ≤ a * t) :
    Reach R (x + a * C * t) (exp (-g)) := by
  refine (r.hard law hC hg hd).mono ?_ le_rfl
  linear_combination C * (g ^ 4 * (he + hm) + budget)

def factor (C : ℝ) := 122 * C + 406 * C ^ 6

lemma run (h : Large C y) (ht : y^4=t) (hm : exp (t/10) ≤ M)
    (hx : 0 ≤ X) (hk : 1 ≤ K) (hxt : X ≤ C*t) (hkt : K ≤ C*t)
    (seed : Seed R X K) (law : Hard R M C (fun g => C*(t+g))) :
    Reach R (factor C*t) (exp (-10*t)) := by
  have ci := h.ci
  have cy := h.cy
  have ten := h.ten
  have hy2 : y^2 ≤ t := by rw [← ht]; exact pow_le_pow_right₀ (by linarith) (by decide)
  have hy : y ≤ t/10 := by nlinarith only [hy2,ten]
  have hyt : y ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hm' : M⁻¹ ≤ exp (-y) := by
    rw [exp_neg]
    exact inv_anti₀ (exp_pos _) ((exp_le_exp.mpr hy).trans hm)
  have he : exp (-C) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hy1 : exp (-y) ≤ 1 := (exp_le_exp.mpr (neg_le_neg cy)).trans he
  have hm1 := hm'.trans hy1
  have r0 : Reach R (101*C*t) (404*C*t) := by
    apply (seed.integrate hk hx 2 (by norm_num)).mono <;> push_cast
    · linear_combination 51*hxt + 50*hkt
    · linear_combination 204*hxt + 200*hkt
  -- The step at C bounds the deficit by 1.
  have r1 := step (406 * C ^ 5 + 2) law ci r0 le_rfl (by positivity) he hm1 (by
    have unit : 1 ≤ C * t := one_le_mul_of_one_le_of_one_le ci ht1
    linear_combination 2 * C ^ 4 * unit + cy + hyt)
  -- At y the quartic factor is exactly t.
  have r2 := step 5 law ci r1 cy (exp_pos _).le hy1 hm1 (by
    rw [ht]
    linear_combination t * he + hyt)
  -- Now the exponential saving pays for the jump to 10t.
  have jump : (10 * t) ^ 4 * exp (-y) ≤ t := by
    refine le_trans ?_ ht1
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    calc
      _ ≤ (y * t) ^ 4 := by gcongr
      _ = y ^ 20 := by
        rw [← ht]
        ring
      _ ≤ _ := h.rate
  have last : exp (-(10 * t)) ≤ exp (-y) := exp_le_exp.mpr (by linarith)
  have r3 := step 14 law ci r2 (by linarith : C ≤ 10 * t) (exp_pos _).le last hm' (by
    linear_combination 3 * jump)
  rw [neg_mul]
  refine r3.mono (le_of_eq ?_) le_rfl
  unfold factor
  ring

theorem main (C : ℝ) (hC : 1 ≤ C)
    : ∃ D : ℝ,
      1 ≤ D
        ∧ ∀ᶠ t : ℝ in atTop, ∀ M : ℝ, exp (t/10) ≤ M →
          ∀ R X K, 0 ≤ X → X ≤ C*t → 1 ≤ K → K ≤ C*t →
          Seed R X K →
          Hard R M C (fun g => C * (t + g)) →
          Reach R (D*t) (exp (-10*t)) := by
  refine ⟨factor C, by unfold factor; linarith [show 0 ≤ C^6 by positivity], ?_⟩
  have large : ∀ᶠ t in atTop, Large C (sqrt (sqrt t)) :=
    (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop).eventually (large_eventually hC)
  filter_upwards [large,eventually_ge_atTop 0] with t h ht
  intro M hm R X K hx hxt hk hkt seed law
  exact run h (by rw [show 4 = 2 * 2 by rfl, pow_mul, sq_sqrt (sqrt_nonneg t), sq_sqrt ht]) hm hx hk
    hxt hkt seed law
