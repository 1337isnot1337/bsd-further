/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.PNT

open Filter Real

open scoped Topology

/-- Moving the cutoff by a fixed amount changes the normalization by a constant factor. -/
theorem tendsto_add_exp {A : ℝ → ℝ} {d : ℝ}
    (ha : Tendsto (fun t => A t / exp t) atTop (𝓝 d)) (x : ℝ) :
    Tendsto (fun t => A (t + x) / exp t) atTop (𝓝 (d * exp x)) := by
  have shifted := ha.comp (tendsto_atTop_add_const_right atTop x tendsto_id)
  refine (shifted.mul_const (exp x)).congr fun t => ?_
  simp only [Function.comp_apply, id_eq, exp_add]
  field_simp

/-- A bound on the first interval propagates along each progression of step `h`. -/
private theorem bound_of_step {F : ℝ → ℝ} {T h B : ℝ} (hh : 0 < h)
    (initial : ∀ t ∈ Set.Icc T (T + h), F t ≤ B)
    (step : ∀ t ≥ T, F (t + h) ≤ F t) :
    ∀ t ≥ T, F t ≤ B := by
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - T) / h)
  have upper := (div_lt_iff₀ hh).mp hn
  clear hn
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at upper
    exact (not_lt.mpr ht (sub_neg.mp upper)).elim
  | succ n ih =>
    by_cases hfirst : t ≤ T + h
    · exact initial t ⟨ht, hfirst⟩
    have hprev : T ≤ t - h := le_sub_iff_add_le.mpr (le_of_not_ge hfirst)
    rw [Nat.cast_succ, add_mul, one_mul] at upper
    have bound := ih (t - h) hprev (by linarith)
    simpa only [sub_add_cancel] using (step (t - h) hprev).trans bound

/-- One positive width detects the normalized limit of a locally bounded function.
The bound on compact intervals need only control the first interval of each tail. -/
theorem exp_window_iff (A : ℝ → ℝ)
    (localBound : ∀ x y, ∃ B : ℝ, ∀ t ∈ Set.Icc x y, |A t| ≤ B)
    {h d : ℝ} (hh : 0 < h) :
    Tendsto (fun t => A t / exp t) atTop (𝓝 d) ↔
      Tendsto (fun t => (A (t + h) - A t) / exp t) atTop (𝓝 (d * (exp h - 1))) := by
  constructor
  · intro ha
    simpa only [sub_div, mul_sub, mul_one] using (tendsto_add_exp ha h).sub ha
  intro hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have growth : 0 < exp h - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hh)
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp hw (δ * (exp h - 1)) (mul_pos hδ growth))
  let E (t : ℝ) := A t - d * exp t
  -- The change in |E| is at most the increase in δ exp(t) over one step.
  have step (t : ℝ) (ht : T ≤ t) :
      |E (t + h)| - δ * exp (t + h) ≤ |E t| - δ * exp t := by
    have small := hT t ht
    rw [Real.dist_eq] at small
    have change : |E (t + h) - E t| ≤ δ * (exp (t + h) - exp t) := by
      have identity : E (t + h) - E t =
          ((A (t + h) - A t) / exp t - d * (exp h - 1)) * exp t := by
        unfold E
        rw [exp_add, sub_mul, div_mul_cancel₀ _ (exp_pos t).ne']
        ring
      rw [identity, abs_mul, abs_of_pos (exp_pos t), exp_add]
      exact (mul_le_mul_of_nonneg_right small.le (exp_pos t).le).trans_eq (by ring)
    have diff := (abs_sub_abs_le_abs_sub (E (t + h)) (E t)).trans change
    linarith only [diff]
  obtain ⟨M, hM⟩ := localBound T (T + h)
  let B := M + |d| * exp (T + h)
  have initial (t : ℝ) (ht : t ∈ Set.Icc T (T + h)) : |E t| - δ * exp t ≤ B := by
    apply (sub_le_self _ (mul_pos hδ (exp_pos t)).le).trans
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (exp_pos t)]
    exact add_le_add (hM t ht) (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht.2) (abs_nonneg d))
  -- After normalization the contribution from the first interval vanishes.
  have vanishes : Tendsto (fun t => B / exp t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_exp_atTop
  filter_upwards [eventually_ge_atTop T, vanishes.eventually (gt_mem_nhds hδ)] with t ht hB
  have bound := bound_of_step (F := fun u => |E u| - δ * exp u) hh initial step t ht
  rw [Real.dist_eq, div_sub' (exp_pos t).ne', mul_comm (exp t) d, abs_div, abs_of_pos (exp_pos t),
    div_lt_iff₀ (exp_pos t)]
  have small := (div_lt_iff₀ (exp_pos t)).mp hB
  change |E t| < ε * exp t
  dsimp only [δ] at bound small
  linarith only [bound, small]

/-- Logarithm of a prime. -/
def logp (p : Nat.Primes) : ℝ := log p.val

/-- Cumulative log-prime sum. -/
def W (x : ℝ) : ℝ := ∑' p : Nat.Primes, if logp p ≤ x then logp p else 0

/-- Qualitative PNT. -/
def Basic : Prop := (fun x => W x - exp x) =o[atTop] exp

/-- Effective PNT. -/
def Effective : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |W x - exp x| ≤ C * exp (x / 2) * (1 + x) ^ 2

theorem logp_pos (p : Nat.Primes) : 0 < logp p := by
  exact log_pos (by exact_mod_cast p.property.one_lt)

theorem finite_logp_le (x : ℝ) : {p : Nat.Primes | logp p ≤ x}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt (exp x)
  apply Set.Finite.of_injOn _ Subtype.val_injective.injOn (Set.finite_Iio n)
  intro p (hp : logp p ≤ x)
  change p.val < n
  change log (p.val : ℝ) ≤ x at hp
  rw [log_le_iff_le_exp (by exact_mod_cast p.property.pos)] at hp
  exact_mod_cast hp.trans_lt hn

/-- Primes up to log-position x. -/
def primesLE (x : ℝ) : Finset Nat.Primes := (finite_logp_le x).toFinset

@[simp]
theorem mem_primesLE {x : ℝ} {p : Nat.Primes} : p ∈ primesLE x ↔ logp p ≤ x :=
  Set.Finite.mem_toFinset _

theorem W_eq_sum (x : ℝ) : W x = ∑ p ∈ primesLE x, logp p := by
  rw [W, tsum_eq_sum (s := primesLE x)]
  · exact Finset.sum_congr rfl fun p hp => ite_eq_left (mem_primesLE.mp hp)
  · exact fun p hp => ite_eq_right (mt mem_primesLE.mpr hp)

/-- Primes in a half-open log-interval (x,y]. -/
def primesOC (x y : ℝ) : Finset Nat.Primes := primesLE y \ primesLE x

@[simp]
theorem mem_primesOC {x y : ℝ} {p : Nat.Primes} : p ∈ primesOC x y ↔ x < logp p ∧ logp p ≤ y := by
  simp [primesOC, and_comm]

theorem weighted_sum_primesOC (a : Nat.Primes → ℝ) {x y : ℝ} (h : x ≤ y) :
    ∑ p ∈ primesOC x y, a p = (∑ p ∈ primesLE y, a p) - ∑ p ∈ primesLE x, a p :=
  Finset.sum_sdiff_eq_sub fun _ hp => mem_primesLE.mpr ((mem_primesLE.mp hp).trans h)

theorem sum_primesOC {x y : ℝ} (h : x ≤ y) : ∑ p ∈ primesOC x y, logp p = W y - W x := by
  rw [weighted_sum_primesOC logp h, W_eq_sum, W_eq_sum]

/-- A single positive log width suffices, even for signed, unbounded coefficients. -/
theorem weighted_window_iff (a : Nat.Primes → ℝ) {h d : ℝ} (hh : 0 < h) :
    Tendsto (fun t => (∑ p ∈ primesLE t, a p) / exp t) atTop (𝓝 d) ↔
      Tendsto (fun t => (∑ p ∈ primesOC t (t + h), a p) / exp t) atTop (𝓝 (d * (exp h - 1))) := by
  simp_rw [fun t : ℝ => weighted_sum_primesOC a (le_add_of_nonneg_right hh.le : t ≤ t + h)]
  refine exp_window_iff (fun t => ∑ p ∈ primesLE t, a p) ?_ hh
  intro x y
  refine ⟨∑ p ∈ primesLE y, |a p|, fun t ht => ?_⟩
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hp => mem_primesLE.mpr ((mem_primesLE.mp hp).trans ht.2))
    (fun _ _ _ => abs_nonneg _)

/-- Subtract shifted cumulative limits, including when the window is empty. -/
theorem tendsto_weighted_add_sum {a : Nat.Primes → ℝ} {d x y : ℝ}
    (ha : Tendsto (fun t => (∑ p ∈ primesLE t, a p) / exp t) atTop (𝓝 d)) (hxy : x ≤ y) :
    Tendsto (fun t => (∑ p ∈ primesOC (t + x) (t + y), a p) / exp t)
      atTop (𝓝 (d * (exp y - exp x))) := by
  simp_rw [fun t : ℝ => weighted_sum_primesOC a (add_le_add_right hxy t), sub_div, mul_sub]
  exact (tendsto_add_exp ha y).sub (tendsto_add_exp ha x)

theorem basic_iff_tendsto_W : Basic ↔ Tendsto (fun t => W t / exp t) atTop (𝓝 1) := by
  rw [Basic, Asymptotics.isLittleO_iff_tendsto (fun t ht => (exp_ne_zero t ht).elim)]
  simp_rw [div_sub_same (exp_ne_zero _)]
  constructor
  · intro h
    simpa only [sub_add_cancel, zero_add] using h.add_const 1
  · intro h
    simpa only [sub_self] using h.sub_const 1

theorem Basic.tendsto_W (h : Basic) : Tendsto (fun t => W t / exp t) atTop (𝓝 1) :=
  basic_iff_tendsto_W.mp h

theorem Basic.tendsto_add_W (h : Basic) (x : ℝ)
    : Tendsto (fun t => W (t + x) / exp t) atTop (𝓝 (exp x)) := by
  simpa only [one_mul] using tendsto_add_exp h.tendsto_W x

theorem Basic.tendsto_add_sum (h : Basic) {x y : ℝ} (hxy : x ≤ y)
    : Tendsto
      (fun t => (∑ p ∈ primesOC (t + x) (t + y), logp p) / exp t)
      atTop (𝓝 (exp y - exp x)) := by
  have ha := h.tendsto_W
  simp_rw [W_eq_sum] at ha
  simpa only [one_mul] using tendsto_weighted_add_sum ha hxy

theorem Basic.prime (h : Basic) {x y : ℝ} (hxy : x < y)
    : ∀ᶠ t in atTop, ∃ p : Nat.Primes, t + x < logp p ∧ logp p < t + y := by
  obtain ⟨z, hz₁, hz₂⟩ := exists_between hxy
  filter_upwards [(h.tendsto_add_sum hz₁.le).eventually
    (lt_mem_nhds (sub_pos.mpr (exp_lt_exp.mpr hz₁)))] with t ht
  obtain ⟨p, hp⟩ : (primesOC (t + x) (t + z)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    simp [hn] at ht
  rw [mem_primesOC] at hp
  exact ⟨p, hp.1, hp.2.trans_lt (add_lt_add_right hz₂ _)⟩

end OAI.NumberTheory.RankCircuits.PNT
