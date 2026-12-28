/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Reader

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M

open Gauss Set MeasureTheory Real

/-- Equally spaced ticks with observations. Use `Brownian` to impose the law. -/
structure Walk (ι : Type*) where
  n : ℕ
  pos : 1 ≤ n
  dt : ℝ
  dt_pos : 0 < dt
  X : ℕ → RV ι

namespace Walk

variable {ι : Type*} (w : Walk ι)

/-- Time of tick. -/
def time (k : ℕ) : ℝ := k * w.dt

/-- Test ticks, starting at `1`. -/
def ticks := Finset.Icc 1 w.n

lemma mem_ticks {k : ℕ} : k ∈ w.ticks ↔ 1 ≤ k ∧ k ≤ w.n := Finset.mem_Icc

lemma last : w.n ∈ w.ticks := w.mem_ticks.mpr ⟨w.pos, le_rfl⟩

lemma time_pos {k : ℕ} (hk : k ∈ w.ticks) : 0 < w.time k :=
  mul_pos (by exact_mod_cast (w.mem_ticks.mp hk).1) w.dt_pos

lemma time_mono : Monotone w.time :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) w.dt_pos.le

/-- Brownian covariance on test ticks. -/
def Brownian (S : Model ι) : Prop :=
  ∀ j ∈ w.ticks, ∀ k ∈ w.ticks, j ≤ k → S.c (w.X j) (w.X k) = w.time j

variable (h : ℝ)

/-- Walk stays above or on the boundary at every test tick. -/
def pass : Set (Sample ι) := {ω | ∀ k ∈ w.ticks, w.time k / 2 - h ≤ w.X k ω}

/-- First failure at tick k. -/
def reject (k : ℕ) : Set (Sample ι) :=
  {ω | w.X k ω < w.time k / 2 - h ∧
    ∀ j ∈ w.ticks, j < k → w.time j / 2 - h ≤ w.X j ω}

variable {k : ℕ}

lemma pass_meas {m : MeasurableSpace (Sample ι)}
    (hm : ∀ j ∈ w.ticks, Measurable[m] (w.X j)) : MeasurableSet[m] (w.pass h) := by
  unfold pass
  simp only [ofPred_forall]
  exact .iInter fun j => .iInter fun hj => measurableSet_le measurable_const (hm j hj)

lemma reject_meas {m : MeasurableSpace (Sample ι)} (hk : k ∈ w.ticks)
    (hm : ∀ j ∈ w.ticks, j ≤ k → Measurable[m] (w.X j)) :
    MeasurableSet[m] (w.reject h k) := by
  unfold reject
  simp only [Set.ofPred_and, ofPred_forall]
  exact (measurableSet_lt (hm k hk le_rfl) measurable_const).inter (.iInter fun j =>
    .iInter fun hj => .iInter fun hjk => measurableSet_le measurable_const (hm j hj hjk.le))

lemma disjoint : (w.ticks : Set ℕ).PairwiseDisjoint (w.reject h) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro ω hi' hj'
  rcases lt_or_gt_of_ne hij with e | e
  · exact (hj'.2 i hi e).not_gt hi'.1
  · exact (hi'.2 j hj e).not_gt hj'.1

lemma reject_union : ⋃ k ∈ w.ticks, w.reject h k = (w.pass h)ᶜ := by
  classical
  ext ω
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, hk, r⟩ p
    exact (p k hk).not_gt r.1
  · intro hn
    change ¬ ∀ k ∈ w.ticks, _ ≤ _ at hn
    push Not at hn
    refine ⟨Nat.find hn, (Nat.find_spec hn).1, (Nat.find_spec hn).2, ?_⟩
    intro j hj hjk
    exact le_of_not_gt fun hj' => Nat.find_min hn hjk ⟨hj, hj'⟩

lemma reject_sum_pull (S : Model ι) (f : Sample ι → Sample ι) (m : Measurable f) :
    ∑ k ∈ w.ticks, S.P.real (f ⁻¹' w.reject h k) = 1 - S.P.real (f ⁻¹' w.pass h) := by
  rw [← measureReal_biUnion_finset, ← preimage_iUnion₂, reject_union, preimage_compl,
    measureReal_compl (m (w.pass_meas _ (by fun_prop)))]
  · simp
  · exact fun _ hi _ hj hij => (w.disjoint h hi hj hij).preimage _
  · exact fun _ hk => m (w.reject_meas _ hk (by fun_prop))

lemma reject_sum (S : Model ι) :
    ∑ k ∈ w.ticks, S.P.real (w.reject h k) = 1 - S.P.real (w.pass h) :=
  w.reject_sum_pull h S id measurable_id

variable {w} {S : Model ι}

/-- For rejection at k we may implement drift α using just tilt up to k. -/
lemma shift_reject (hw : w.Brownian S) (α : ℝ) (hk : k ∈ w.ticks) :
    S.shift (α • w.X w.n) ⁻¹' w.reject h k =
      S.shift (α • w.X k) ⁻¹' w.reject h k := by
  -- Rejection is readable from the prefix. Both shifts agree on that prefix.
  let Y (j : {j // j ∈ w.ticks ∧ j ≤ k}) := w.X j.val
  have m : MeasurableSet[sees Y] (w.reject h k) :=
    w.reject_meas h hk fun j hj hjk => sees_eval Y ⟨j, hj, hjk⟩
  obtain ⟨A, _, e⟩ := m
  rw [← e, preimage_preimage, preimage_preimage]
  apply congrArg (fun f => f ⁻¹' A)
  funext ω j
  obtain ⟨j, hj, hjk⟩ := j
  simp only [Function.comp_apply, Y, S.eval_shift, S.c_smul_right,
    hw _ hj _ w.last (w.mem_ticks.mp hj).2, hw _ hj _ hk hjk]

/-- The rejection probabilities under shifts stopped at each rejection tick
sum to the failure probability under the final shift. -/
lemma reject_sum_shift (hw : w.Brownian S) (α : ℝ) :
    ∑ k ∈ w.ticks, S.P.real (S.shift (α • w.X k) ⁻¹' w.reject h k) =
      1 - S.P.real (S.shift (α • w.X w.n) ⁻¹' w.pass h) := by
  rw [← w.reject_sum_pull h S _ (S.shift_meas _)]
  exact Finset.sum_congr rfl fun k hk => congrArg S.P.real (shift_reject h hw α hk).symm

/-- At the first rejection the likelihood under unit drift is at most `exp (-h)`. -/
lemma power_unit (hw : w.Brownian S) :
    1 - exp (-h) ≤ S.P.real (S.shift (w.X w.n) ⁻¹' w.pass h) := by
  have mass := reject_sum_shift h hw 1
  simp only [one_smul] at mass
  rw [sub_le_comm, ← mass]
  calc
    _ ≤ ∑ k ∈ w.ticks, S.P.real (w.reject h k) * exp (-h) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      rw [S.prob_shift _ (w.reject_meas _ hk (by fun_prop)), hw _ hk _ hk le_rfl]
      rw [← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_of_nonneg (fun _ _ => (exp_pos _).le) ?_ (integrableOn_const ..)
      intro ω hω
      exact exp_le_exp.mpr (by linarith [hω.1])
    _ ≤ _ := by
      rw [← Finset.sum_mul, reject_sum]
      exact mul_le_of_le_one_left (exp_pos _).le (sub_le_self _ measureReal_nonneg)

lemma pass_upper (hw : w.Brownian S) :
    S.P.real (w.pass h) ≤ exp (h / 2 - w.time w.n / 8) := by
  refine S.chernoff ((1 / 2 : ℝ) • w.X w.n) (fun ω hω => ?_)
  rw [S.c_smul_left, S.c_smul_right, hw _ w.last _ w.last le_rfl, RV.smul_eval]
  linarith [hω _ w.last]

variable {h} {ε : ℝ}

/-- Large overshoot at rejection requires a large negative last step. -/
lemma overshoot (hw : w.Brownian S) (h0 : 0 ≤ h) (ε0 : 0 ≤ ε) (hk : k ∈ w.ticks) :
    S.P.real (w.reject h k \ {ω | w.time k / 2 - (h + ε + w.dt / 2) ≤ w.X k ω})
      ≤ exp (-ε ^ 2 / (2 * w.dt)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (w.mem_ticks.mp hk).1)
  -- Before the first tick use zero. Brownian covariance is assumed only on test ticks.
  obtain ⟨Y, var, cov, prev⟩ : ∃ Y : RV ι,
      S.c Y Y = w.time k ∧ S.c Y (w.X (k + 1)) = w.time k ∧
      ∀ ω ∈ w.reject h (k + 1), w.time k / 2 - h ≤ Y ω := by
    by_cases kz : k = 0
    · subst k
      refine ⟨0, ?_⟩
      simp [time, h0]
    have hkm : k ∈ w.ticks :=
      w.mem_ticks.mpr ⟨Nat.pos_of_ne_zero kz, Nat.le_of_succ_le (w.mem_ticks.mp hk).2⟩
    exact ⟨w.X k, hw _ hkm _ hkm le_rfl, hw _ hkm _ hk (Nat.le_succ k),
      fun _ r => r.2 k hkm (Nat.lt_succ_self k)⟩
  have dt : w.time (k + 1) = w.time k + w.dt := by
    simp [time, add_mul]
  apply S.chernoff_at (Y - w.X (k + 1)) ε0 w.dt_pos
  · rw [S.c_sub_left, S.c_sub_right, S.c_sub_right, S.symm (w.X (k + 1)) Y,
      var, cov, hw _ hk _ hk le_rfl, dt]
    linarith
  · rintro ω ⟨r, hbad⟩
    simp only [mem_ofPred_eq, not_le, dt] at hbad
    rw [RV.sub_eval]
    linarith [prev ω r]

/-- Keep the exponential likelihood at rejection. In units of the drift, the
overshoot, half-step and quadratic correction each cost at most `ε` outside
the exceptional event. The shifted rejection events are disjoint. -/
lemma exp_cost {α : ℝ} (hw : w.Brownian S) (h0 : 0 ≤ h)
    (ε0 : 0 ≤ ε) (α0 : 0 ≤ α) (step : w.dt / 2 ≤ ε) (small : α * w.time w.n / 2 ≤ ε) :
    ∑ k ∈ w.ticks, exp (α * (w.time k / 2 - (h + 3 * ε))) * S.P.real (w.reject h k) ≤
      1 + w.n * exp (ε - ε ^ 2 / (2 * w.dt)) := by
  have piece (k) (hk : k ∈ w.ticks) :
      exp (α * (w.time k / 2 - (h + 3 * ε))) * S.P.real (w.reject h k) ≤
        S.P.real (S.shift (α • w.X k) ⁻¹' w.reject h k) + exp (ε - ε ^ 2 / (2 * w.dt)) := by
    have corr : α * w.time k / 2 ≤ ε :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (w.time_mono (w.mem_ticks.mp hk).2) α0) (by norm_num)).trans small
    let A := {ω | w.time k / 2 - (h + ε + w.dt / 2) ≤ w.X k ω}
    have m : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
    rw [← measureReal_inter_add_sdiff m, mul_add]
    apply add_le_add
    · have good : MeasurableSet (w.reject h k ∩ A) := (w.reject_meas h hk (by fun_prop)).inter m
      refine (S.le_prob_shift (α • w.X k) good ?_).trans (measureReal_mono fun _ hω => hω.1)
      rintro ω ⟨_, hA⟩
      rw [exp_le_exp, S.c_smul_left, S.c_smul_right, hw _ hk _ hk le_rfl, RV.smul_eval]
      simp only [A, mem_ofPred_eq] at hA
      linear_combination α * (hA + step + corr)
    · rw [sub_eq_add_neg ε, exp_add, ← neg_div]
      refine mul_le_mul (exp_le_exp.mpr ?_) (overshoot hw h0 ε0 hk) measureReal_nonneg (exp_pos _).le
      linear_combination corr + α * h0 + 3 * α * ε0
  have bound := Finset.sum_le_sum piece
  rw [Finset.sum_add_distrib, reject_sum_shift h hw α,
    Finset.sum_const, nsmul_eq_mul, show w.ticks.card = w.n by simp [ticks]] at bound
  exact bound.trans (add_le_add (sub_le_self _ measureReal_nonneg) le_rfl)

/-- If the signal event typically carries enough positive regression in
the walk, it has (approximately) the unit-drift pass bound, relatively to
its own probability. -/
lemma pass_signal {J : Type*} (hw : w.Brownian S) (Y : J → RV ι)
    {A : Set (Sample ι)} (m : MeasurableSet[sees Y] A)
    (Z : RV ι) (z0 z1 : ℝ) (g : ℕ → ℝ)
    (gc : ∀ k ∈ w.ticks, ∀ j, S.c (w.X k) (Y j) = g k * S.c Z (Y j))
    (g0 : ∀ k ∈ w.ticks, 0 ≤ g k)
    (g1 : ∀ k ∈ w.ticks, w.time k - ε ≤ g k * (z1 - z0)) :
    (1 - exp (-(h - ε)) - S.P.real {ω | z0 < Z ω}) * S.P.real A ≤
      S.P.real (w.pass h ∩ A) + S.P.real (A ∩ {ω | Z ω < z1}) := by
  -- Residual walk U independent of Y. Event B: pass if we use Z=z1.
  let U (k : (w.ticks : Set ℕ)) := w.X k.val - g k.val • Z
  let B : Set (Sample ι) := {ω | ∀ k, w.time k.val / 2 - h ≤ U k ω + g k.val * z1}
  have mb : MeasurableSet[sees U] B := by
    unfold B
    rw [ofPred_forall]
    exact .iInter (fun k =>
      measurableSet_le measurable_const ((sees_eval _ k).add measurable_const))
  calc
    _ ≤ S.P.real B * S.P.real A := by
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      rw [sub_le_iff_le_add]
      -- Pass under unit drift with offset h-ε, and Z≤z0, suffice for B.
      apply (power_unit _ hw).trans
      apply le_trans _ (measureReal_union_le ..)
      refine measureReal_mono ?_
      intro ω p
      by_cases z : z0 < Z ω
      · exact Or.inr z
      left
      rintro ⟨k, hk⟩
      have r := p k hk
      rw [S.eval_shift, hw _ hk _ w.last (w.mem_ticks.mp hk).2] at r
      simp only [U, RV.sub_eval, RV.smul_eval]
      linarith [g1 k hk, mul_le_mul_of_nonneg_left (not_lt.mp z) (g0 k hk)]
    _ = S.P.real (B ∩ A) := by
      symm
      refine S.independent U Y ?_ mb m
      rintro ⟨k, hk⟩ j
      simp [U, gc k hk j]
    _ ≤ _ := by
      apply le_trans _ (measureReal_union_le ..)
      refine measureReal_mono ?_
      rintro ω ⟨b, a⟩
      by_cases z : Z ω < z1
      · exact Or.inr ⟨a, z⟩
      refine Or.inl ⟨?_, a⟩
      intro k hk
      have r := b ⟨k, hk⟩
      simp only [U, RV.sub_eval, RV.smul_eval] at r
      linarith [mul_le_mul_of_nonneg_left (not_lt.mp z) (g0 k hk)]

end Walk
end OAI.NumberTheory.HeckeWeil.M
