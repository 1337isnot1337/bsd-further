/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.LP

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real Filter
variable {R : Region} {C M p X K x d g : ℝ}

lemma Reach.mono {x' d' : ℝ} (r : Reach R x d) (hx : x ≤ x') (hd : d ≤ d') :
    Reach R x' d' := by
  refine Frequently.mono r ?_
  rintro w ⟨u, hu, h, hh, hx0, hd0⟩
  exact ⟨u, hu, h, hh, hx0.trans hx, hd0.trans hd⟩

lemma Reach.hard {c : ℝ → ℝ} (r : Reach R x d) (law : Hard R M C c)
    (hC : 1 ≤ C) (hg : C ≤ g) (hd : 0 ≤ d) :
    Reach R (x + C*g^4*(d + exp (-g) + M⁻¹) + c g) (exp (-g)) := by
  apply frequently_atTop.2
  intro W
  obtain ⟨w, hw, ⟨u, hu, h, hh, hx, hd0⟩, step⟩ :=
    frequently_atTop.1 (Frequently.and_eventually r (law g hg)) W
  obtain ⟨w', hw', h', hh', hd', hx'⟩ := step u hu h hh
  refine ⟨w', hw.trans hw', u, hu, h', hh', hx'.trans ?_, hd'⟩
  gcongr
  exact max_le hd hd0

/-- Keep the update if it lowers the deficit bound by at least `δ`.
Otherwise its cap bounds the old deficit and the transfer gives a cheap clip. -/
lemma Reach.split (δ : ℝ) (r : Reach R x d) (law : Soft R p C)
    (hC : 1 ≤ C) (hg : C ≤ g) :
    Reach R (x + exp (-g) * (2 + d)) (d - δ) ∨
    d - δ ≤ C * g ∧ Reach R (x + C * p * g) (δ + 2 * exp (-g)) := by
  -- For each requested width either output suffices. One occurs cofinally.
  unfold Reach
  rw [← frequently_and_distrib_left, ← frequently_or_distrib]
  apply frequently_atTop.2
  intro W
  obtain ⟨w, ⟨u, hu, h, hh, hx, hd⟩, step⟩ :=
    (Frequently.and_eventually r (law g hg W)).exists
  obtain ⟨w', hw', h', hh', w'', hw'', h'', hh'', t, _, ht, drop, cap, hx', hd'', hx''⟩ :=
    step u hu h hh
  rcases le_total h'.d (d - δ) with update | large
  · refine ⟨w', hw', Or.inl ⟨u, hu, h', hh', hx'.trans ?_, update⟩⟩
    have he : exp (-g) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    gcongr 2
    linarith only [hd, ht, he]
  refine ⟨w'', hw'', Or.inr ⟨large.trans cap, u, hu, h'', hh'',
    hx''.trans (add_le_add hx le_rfl), ?_⟩⟩
  linarith only [large, hd, drop, hd'']

/-- Large enough for uniform exponential estimates. -/
structure Large (C y : ℝ) : Prop where
  ci : 1 ≤ C
  cy : C ≤ y
  ten : 10 ≤ y
  rate : y ^ 20 ≤ exp y

lemma large_eventually (hC : 1 ≤ C) : ∀ᶠ y in atTop, Large C y := by
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop 10,
    (tendsto_exp_div_pow_atTop 20).eventually (eventually_ge_atTop 1)] with y hy h10 hrate
  exact ⟨hC, hy, h10, (one_le_div (by positivity : 0 < y^20)).mp hrate⟩
