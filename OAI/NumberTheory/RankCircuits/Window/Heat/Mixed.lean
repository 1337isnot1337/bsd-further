/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Window.Kernel
public import OAI.NumberTheory.RankCircuits.Window.Heat.Cov

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

variable (S : Set Nat.Primes)

def mass (d : ℝ) : ℝ := ∑ q ∈ patch S d, weight q

lemma kernel_sub (f g : PPIdx → ℝ) (d : ℝ) :
    kernel S f d - kernel S g d = kernel S (fun q => f q - g q) d := by
  simp [kernel, mul_sub, Finset.sum_sub_distrib]

lemma kernel_mul (f : PPIdx → ℝ) (a d : ℝ) :
    kernel S f d * a = kernel S (fun q => f q * a) d := by
  simp [kernel, Finset.sum_mul, mul_assoc]

/-- A pointwise bound on any finite set containing the patch gives a weighted
bound independent of the tent factors. -/
lemma kernel_bound {f g : PPIdx → ℝ} {d : ℝ} {u : Finset PPIdx}
    (hs : patch S d ⊆ u) (h : ∀ q ∈ u, |f q| ≤ g q) :
    |kernel S f d| ≤ ∑ q ∈ u, weight q * g q := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans ?_
  refine Finset.sum_le_sum fun q hq => ?_
  rw [abs_mul, abs_of_nonneg (mul_nonneg (weight_pos _).le (tent_nonneg _))]
  have ht : tent (d - shift q) ≤ 1 := (tent_le _).trans (by linarith [width_lt_half])
  exact mul_le_mul (mul_le_of_le_one_right (weight_pos q).le ht) (h q hq)
    (abs_nonneg _) (weight_pos q).le

lemma int_kernel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → PPIdx → ℝ} (h : ∀ q, Integrable (fun x => f x q) μ) (d : ℝ) :
    ∫ x, kernel S (f x) d ∂μ = kernel S (fun q => ∫ x, f x q ∂μ) d := by
  unfold kernel
  rw [integral_finsetSum _ (fun q _ => (h q).const_mul _)]
  simp_rw [integral_const_mul]

variable (θ : Nat.Primes → ℝ)

def mixed (d a b : ℝ) : ℝ := kernel S (fun q => clipCov (ppAngle θ q) a b) d

/-- At a fixed distance only finitely many prime powers contribute. -/
lemma mixed_tendsto (d : ℝ) :
    Tendsto (fun t : ℝ × ℝ => mixed S θ d t.1 t.2) atTop (𝓝 (K S θ d)) := by
  unfold mixed K kernel
  exact tendsto_finsetSum _ fun q _ => (clipCov_tendsto _).const_mul _

lemma mixed_bound (d a b : ℝ) : |mixed S θ d a b| ≤ mass S d * 2 := by
  rw [mass, Finset.sum_mul]
  exact kernel_bound S (Finset.Subset.refl _) (fun _ _ => clipCov_le ..)

@[fun_prop] lemma measurable_mixed (d : ℝ) :
    Measurable fun p : ℝ × ℝ => mixed S θ d p.1 p.2 := by
  unfold mixed kernel
  fun_prop

/-- A bound uniform in the two clipping levels. -/
def MixedBound (d B : ℝ) : Prop :=
  ∀ a b, |mixed S θ d a b| ≤ B

/-- For all distances `d ≤ D`, one finite set of prime powers gives both
a uniform bound and a common clipping threshold for each positive tolerance. -/
lemma mixed_local (D : ℝ) :
    (∃ C : ℝ, ∀ d ≤ D, MixedBound S θ d C) ∧
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, ∀ d ≤ D, ∀ a ≥ r, ∀ b ≥ r,
      |mixed S θ d a b - K S θ d| ≤ ε := by
  let u := (finite_shift_le (D+1)).toFinset
  have hs (d : ℝ) (hd : d ≤ D) : patch S d ⊆ u := by
    intro q hq
    rw [Set.Finite.mem_toFinset]
    change shift q ≤ D + 1
    linarith [(abs_le.mp ((mem_patch S).mp hq).2).1]
  constructor
  · refine ⟨∑ q ∈ u, weight q * 2, fun d hd a b => ?_⟩
    exact kernel_bound S (hs d hd) (fun _ _ => clipCov_le ..)
  -- The sum of absolute errors over the fixed set controls every patch.
  let err (q : PPIdx) (t : ℝ × ℝ) :=
    clipCov (ppAngle θ q) t.1 t.2 - 2 * cos (ppAngle θ q)
  have h : Tendsto (fun t => ∑ q ∈ u, weight q * |err q t|) atTop (𝓝 0) := by
    simpa only [err, Real.dist_eq, mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum u fun q _ =>
        (tendsto_iff_dist_tendsto_zero.mp (clipCov_tendsto (ppAngle θ q))).const_mul (weight q)
  intro ε he
  obtain ⟨r, hr⟩ := eventually_atTop_prod_self'.mp (h.eventually_le_const he)
  refine ⟨r, fun d hd a ha b hb => ?_⟩
  rw [mixed, K, kernel_sub]
  refine le_trans ?_ (hr a ha b hb)
  exact kernel_bound S (hs d hd) (fun _ _ => le_rfl)

end OAI.NumberTheory.RankCircuits.Window
