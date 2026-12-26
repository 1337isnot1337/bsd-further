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

lemma Reach.lower (r : Reach R x d) (seed : Seed R X K) : -1 ≤ d := by
  obtain ⟨w, ⟨u, hu, h, hh, -, hd⟩, L, hL⟩ := (Frequently.and_eventually r seed).exists
  obtain ⟨_, high⟩ := hL.high
  exact ((high u hu).1 h hh).2.trans hd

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

/-- At threshold `z`, keep the update if it transfers at least `z`.
A smaller transfer gives a clip and is possible only for positive `z`. -/
private lemma soft_or_clip (z : ℝ) (r : Reach R x d) (law : Soft R p C)
    (hC : 1 ≤ C) (hg : C ≤ g) :
    Reach R (x + exp (-g) * (2 + d)) (min (C * g) (d - z + exp (-g))) ∨
    0 < z ∧ Reach R (x + C * p * g) (z + exp (-g)) := by
  -- For each requested width either output suffices. One occurs cofinally.
  unfold Reach
  rw [← frequently_and_distrib_left, ← frequently_or_distrib]
  apply frequently_atTop.2
  intro W
  obtain ⟨w, ⟨u, hu, h, hh, hx, hd⟩, step⟩ :=
    (Frequently.and_eventually r (law g hg W)).exists
  obtain ⟨w', hw', h', hh', w'', hw'', h'', hh'', t, ht0, ht, drop, cap, hx', hd'', hx''⟩ :=
    step u hu h hh
  rcases lt_or_ge t z with small | large
  · exact ⟨w'', hw'', Or.inr ⟨ht0.trans_lt small, u, hu, h'', hh'',
      hx''.trans (add_le_add hx le_rfl), hd''.trans (add_le_add small.le le_rfl)⟩⟩
  refine ⟨w', hw', Or.inl ⟨u, hu, h', hh', hx'.trans ?_, le_min cap (drop.trans ?_)⟩⟩
  · have he : exp (-g) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    gcongr 2
    linarith only [hd, ht, he]
  · gcongr

lemma Reach.soft (r : Reach R x d) (law : Soft R p C) (hC : 1 ≤ C) (hg : C ≤ g) :
    Reach R (x + exp (-g) * (2 + d)) (C * g) := by
  have update := (soft_or_clip 0 r law hC hg).resolve_right (fun h => lt_irrefl _ h.1)
  exact update.mono le_rfl (min_le_left ..)

lemma Reach.split (z : ℝ) (r : Reach R x d) (law : Soft R p C)
    (hC : 1 ≤ C) (hg : C ≤ g) :
    Reach R (x + exp (-g) * (2 + d)) (d - z + exp (-g)) ∨
    Reach R (x + C * p * g) (z + exp (-g)) :=
  (soft_or_clip z r law hC hg).imp (fun h => h.mono le_rfl (min_le_right ..)) And.right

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
