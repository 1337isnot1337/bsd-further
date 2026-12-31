/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Sharp.LP.Seed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.LP

open Real
namespace Iterate

/-- A factor bounded by `exp y` costs at most `y` in the exponent. -/
private lemma absorb {a b c y : ℝ} (ha : a ≤ exp y) (h : y + b ≤ c) :
    a * exp b ≤ exp c := by
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
  exact ha.trans (exp_le_exp.mpr (le_sub_iff_add_le.mpr h))

lemma exp_step (y : ℝ) : 2*exp (-(y+1)) ≤ exp (-y) := by
  have two : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  exact absorb two (by linarith)

variable {C p X K M y G : ℝ} {R : Region}

/-- The exponential dominates both the soft update factor and the clip error factor. -/
private lemma softFactor (h : Large C y) : 2 + 12 * C * y ≤ exp y := by
  have ten := h.ten
  calc
    _ ≤ 14 * y ^ 2 := by nlinarith [h.cy]
    _ ≤ y ^ 4 := by nlinarith [show 14 ≤ y ^ 2 by nlinarith]
    _ ≤ y ^ 20 := pow_le_pow_right₀ (by linarith) (by decide)
    _ ≤ _ := h.rate

/-- Minimize the scale `y ≥ G` with deficit bound `12 * C * (y - G)`.
Lowering the scale by `ε = exp (-3 * G)` releases enough budget for a soft
update at `5 * y`. Near the infimum, either the deficit is already small
or the update falls short and its cap forces `y ≤ 2 * G`, making the clip affordable. -/
lemma clip (big : ∀ y ≥ G, Large C y) (hp : exp (-G) ≤ p) (hx : 0 ≤ X) (hk : 1 ≤ K)
    (seed : Seed R X K) (law : Soft R p C) :
    Reach R (X + (4 + 10*C*G)*p) (exp (-2*G)) := by
  have h := big G le_rfl
  have ci := h.ci
  have ten := h.ten
  have hp0 := (exp_pos _).trans_le hp
  let ε := exp (-3 * G)
  let S := {y : ℝ | G ≤ y ∧ Reach R (X + p + exp (-y)) (12 * C * (y - G))}
  obtain ⟨d, r⟩ := seed.precise hk hx hp0
  have start : S.Nonempty := by
    refine ⟨G + |d|, le_add_of_nonneg_right (abs_nonneg _), r.mono (by bound) ?_⟩
    nlinarith only [ci, le_abs_self d, abs_nonneg d]
  obtain ⟨y, ⟨hy, reach⟩, near⟩ :=
    exists_lt_of_csInf_lt start (lt_add_of_pos_right (sInf S) (exp_pos (-3 * G)))
  have room := (exp_le_exp.mpr (neg_le_neg hy)).trans hp
  have small : 12 * C * ε + 2 * exp (-(5 * y)) ≤ exp (-2 * G) := by
    have factor : 12 * C + 2 ≤ exp G := le_trans (by nlinarith only [ci, ten]) (softFactor h)
    have he : exp (-(5 * y)) ≤ ε := exp_le_exp.mpr (by linarith)
    have total : (12 * C + 2) * ε ≤ exp (-2 * G) := absorb factor (by linarith)
    linear_combination 2 * he + total
  rcases le_total (y - ε) G with done | lower
  · have spare : 0 ≤ C * G * p := by positivity
    refine reach.mono (by linarith) ?_
    linear_combination 12 * C * done + small + 2 * (exp_pos (-(5 * y))).le
  rcases reach.split (12 * C * ε) law ci (show C ≤ 5 * y by linarith [h.cy]) with
    update | ⟨cap, clipped⟩
  · -- The extra budget is exp (-y) * (exp ε - 1), at least exp (-y) * ε.
    have fee : exp (-(5 * y)) * (2 + 12 * C * (y - G)) ≤ exp (-y) * ε := by
      unfold ε
      rw [mul_comm, ← exp_add]
      refine absorb ?_ (show y + -(5 * y) ≤ -y + -3 * G by linarith)
      exact le_trans (by nlinarith only [ci, ten]) (softFactor (big y hy))
    have better : y - ε ∈ S := by
      refine ⟨lower, update.mono ?_ (by linarith)⟩
      rw [show -(y - ε) = -y + ε by ring, exp_add]
      linear_combination fee + exp (-y) * add_one_le_exp ε
    have bound := csInf_le (show BddBelow S from ⟨G, fun _ hs => hs.1⟩) better
    exact (not_lt_of_ge bound (sub_lt_iff_lt_add.mpr near)).elim
  · have scale : y ≤ 2 * G := by
      have tiny : ε ≤ 1 := exp_le_one_iff.mpr (by linarith)
      apply le_of_mul_le_mul_left _ (show 0 < C by positivity)
      nlinarith only [cap, ci, ten, tiny]
    refine clipped.mono ?_ small
    linear_combination room + 5 * C * p * scale + 2 * hp0.le

/-- At scale `y + 1` the two exponential errors cost at most `exp (-y)`.
Keep the quartic charge separate for the sum over all steps. -/
lemma upStep (h : Large C y)
    (law : Hard R M C (fun _ => 0)) (r : Reach R X (exp (-2 * y))) :
    Reach R (X + exp (-y) + C * (2 * (y + 1)) ^ 4 * M⁻¹) (exp (-2 * (y + 1))) := by
  obtain ⟨ci, cy, ten, rate⟩ := h
  have y1 := ci.trans cy
  have hg : C ≤ 2 * (y + 1) := by linarith
  rw [neg_mul]
  apply (r.hard law ci hg (exp_pos _).le).mono _ le_rfl
  have factor : 2 * (C * (2 * (y + 1)) ^ 4) ≤ exp y := by
    calc
      _ ≤ y * (y * (y ^ 2) ^ 4) := by
        have : 2 * (y + 1) ≤ y ^ 2 := by nlinarith
        gcongr
        linarith
      _ = y ^ 10 := by ring
      _ ≤ y ^ 20 := pow_le_pow_right₀ y1 (by decide)
      _ ≤ _ := rate
  have he : exp (-(2 * (y + 1))) ≤ exp (-2 * y) := exp_le_exp.mpr (by linarith)
  have errors : 2 * (C * (2 * (y + 1)) ^ 4) * exp (-2 * y) ≤ exp (-y) :=
    absorb factor (by linarith)
  linear_combination errors + C * (2 * (y + 1)) ^ 4 * he

lemma up (big : ∀ y ≥ G, Large C y) (hm : 1 ≤ M)
    (law : Hard R M C (fun _ => 0)) (r : Reach R X (exp (-2*G))) (g : ℝ) :
    Reach R (X + 2*exp (-G) + 16*g^6*M⁻¹) (exp (-g)) := by
  have hG := (big G le_rfl).ten
  rcases le_total g (2*G) with hg|hg
  · exact r.mono ((le_add_of_nonneg_right (by positivity : 0 ≤ 2*exp (-G))).trans
      (le_add_of_nonneg_right (by positivity))) (exp_le_exp.mpr (by linarith))
  have ci := (big G le_rfl).ci
  have cg : C ≤ g := by linarith [(big G le_rfl).cy]
  -- Reserve the geometric tail and bound each quartic charge at scale g.
  have iterate (n : ℕ) (hn : G + n ≤ g) :
      Reach R (X + 2 * exp (-G) - 2 * exp (-(G + n)) + n * (C * (2 * g) ^ 4 * M⁻¹))
        (exp (-2 * (G + n))) := by
    induction n with
    | zero => simpa using r
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc] at hn ⊢
      have step := upStep (big (G + n) (by simp)) law (ih (by linarith))
      have charge : C * (2 * (G + n + 1)) ^ 4 * M⁻¹ ≤ C * (2 * g) ^ 4 * M⁻¹ := by
        gcongr
      exact step.mono (by linarith only [charge, exp_step (G + n)]) le_rfl
  -- With g ≥ 2G, taking ⌊g / 2⌋ steps ends between g / 2 and g.
  have hn := Nat.floor_le (by linarith : 0 ≤ g / 2)
  have endScale : g ≤ 2 * (G + ⌊g / 2⌋₊) := by linarith [Nat.lt_floor_add_one (g / 2)]
  refine (iterate ⌊g / 2⌋₊ (by linarith)).mono ?_ (exp_le_exp.mpr (by linarith))
  refine add_le_add (sub_le_self _ (by positivity)) ?_
  calc
    _ ≤ g * (g * (2 * g) ^ 4 * M⁻¹) := by
      have steps : (⌊g / 2⌋₊ : ℝ) ≤ g := by linarith
      have hg0 := ci.trans cg
      gcongr
    _ = _ := by ring
