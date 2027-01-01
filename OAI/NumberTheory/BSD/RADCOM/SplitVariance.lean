/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variance of a binary split

The difference between the energy gain and the squared deviations depends
only on the error in the first moment. The same comparison applies to a
finite profile, a summable family of tests and a centered Bernoulli recursion.
-/

namespace OAI.NumberTheory.BSD.RADCOM.SplitVariance

/-- The first moment accounts for the entire error in the variance formula. -/
public theorem sq_split_defect (a b x y z : ℝ) :
    a * y ^ 2 + b * z ^ 2 - (a + b) * x ^ 2 =
      a * (y - x) ^ 2 + b * (z - x) ^ 2 + 2 * (x * (a * y + b * z - (a + b) * x)) := by
  ring

public theorem sq_split_iff {a b x y z : ℝ} :
    a * (y - x) ^ 2 + b * (z - x) ^ 2 ≤ a * y ^ 2 + b * z ^ 2 - (a + b) * x ^ 2 ↔
      0 ≤ x * (a * y + b * z - (a + b) * x) := by
  rw [sq_split_defect, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left zero_lt_two]

private theorem sq_split_le {a b x y z : ℝ} (hab : a + b = 1)
    (hx : 0 ≤ x) (h : x ≤ a * y + b * z) :
    a * (y - x) ^ 2 + b * (z - x) ^ 2 ≤ a * y ^ 2 + b * z ^ 2 - x ^ 2 := by
  have split := sq_split_iff (a := a) (b := b) (x := x) (y := y) (z := z)
  rw [hab, one_mul, one_mul] at split
  exact split.mpr (mul_nonneg hx (sub_nonneg.mpr h))

/-- A nonnegative profile below the mixture controls deviations of both factors. -/
public theorem profile_variance {ι : Type*} (s : Finset ι) {x y z : ι → ℝ} {a b : ℝ}
    (hab : a + b = 1) (hx : ∀ i ∈ s, 0 ≤ x i)
    (h : ∀ i ∈ s, x i ≤ a * y i + b * z i) :
    ∑ i ∈ s, (a * (y i - x i) ^ 2 + b * (z i - x i) ^ 2) ≤
      a * ∑ i ∈ s, y i ^ 2 + b * ∑ i ∈ s, z i ^ 2 - ∑ i ∈ s, x i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i hi => sq_split_le hab (hx i hi) (h i hi)

section
variable {ι : Type*} {w x y z : ι → ℝ} {a b X Y Z : ℝ}

private theorem hasSum_gap
    (hx : HasSum (fun i => w i * (x i) ^ 2) X)
    (hy : HasSum (fun i => w i * (y i) ^ 2) Y)
    (hz : HasSum (fun i => w i * (z i) ^ 2) Z) :
    HasSum (fun i => w i * (a * (y i) ^ 2 + b * (z i) ^ 2 - (a + b) * (x i) ^ 2))
      (a * Y + b * Z - (a + b) * X) := by
  refine (((hy.mul_left a).add (hz.mul_left b)).sub (hx.mul_left (a + b))).congr_fun fun i => ?_
  ring

/-- When the first moments agree, all of the energy gain is variance. -/
public theorem hasSum_variance
    (hx : HasSum (fun i => w i * (x i) ^ 2) X)
    (hy : HasSum (fun i => w i * (y i) ^ 2) Y)
    (hz : HasSum (fun i => w i * (z i) ^ 2) Z)
    (h : ∀ i, a * y i + b * z i = (a + b) * x i) :
    HasSum (fun i => w i * (a * (y i - x i) ^ 2 + b * (z i - x i) ^ 2))
      (a * Y + b * Z - (a + b) * X) := by
  refine (hasSum_gap (a := a) (b := b) hx hy hz).congr_fun fun i => ?_
  rw [sq_split_defect, h i, sub_self, mul_zero, mul_zero, add_zero]

/-- A one-sided first moment condition suffices for summability and an upper bound. -/
public theorem split_variance
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ i, 0 ≤ w i)
    (hx : HasSum (fun i => w i * (x i) ^ 2) X)
    (hy : HasSum (fun i => w i * (y i) ^ 2) Y)
    (hz : HasSum (fun i => w i * (z i) ^ 2) Z)
    (h : ∀ i, 0 ≤ x i * (a * y i + b * z i - (a + b) * x i)) :
    ∃ V : ℝ, HasSum (fun i => w i * (a * (y i - x i) ^ 2 + b * (z i - x i) ^ 2)) V ∧
      V ≤ a * Y + b * Z - (a + b) * X := by
  have gap := hasSum_gap (a := a) (b := b) hx hy hz
  have bound i := mul_le_mul_of_nonneg_left (sq_split_iff.mpr (h i)) (hw i)
  have summable := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hw i) (add_nonneg (mul_nonneg ha (sq_nonneg _))
      (mul_nonneg hb (sq_nonneg _)))) bound gap.summable
  exact ⟨_, summable.hasSum, hasSum_le bound summable.hasSum gap⟩

end

/-- Taking positive parts preserves the upper recursion. -/
private theorem positive_part_le {c x y z : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : x ≤ (1 - c) * y + c * z) :
    max x 0 ≤ (1 - c) * max y 0 + c * max z 0 := by
  have ha := sub_nonneg.mpr hc'
  apply max_le
  · exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ha)
      (mul_le_mul_of_nonneg_left (le_max_left ..) hc))
  · exact add_nonneg (mul_nonneg ha (le_max_right ..)) (mul_nonneg hc (le_max_right ..))

private theorem sq_le_mixture {c x y z : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hx : 0 ≤ x) (h : x ≤ (1 - c) * y + c * z) :
    x ^ 2 ≤ (1 - c) * y ^ 2 + c * z ^ 2 := by
  have bound := sq_split_le (sub_add_cancel 1 c) hx h
  exact sub_nonneg.mp ((add_nonneg (mul_nonneg (sub_nonneg.mpr hc') (sq_nonneg _))
    (mul_nonneg hc (sq_nonneg _))).trans bound)

/-- Center the deficit before taking its positive part. Each remaining Bernoulli
step contributes exactly `c * (1 - c)` to the second moment. -/
public theorem propagate_sq {ι : Type*} [DecidableEq ι] (m : Finset ι → Finset ι → ℝ)
    {c b u : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (base : ∀ s, m ∅ s ≤ max (b - s.card) 0 * u)
    (step : ∀ k i, i ∉ k → ∀ s, Disjoint (insert i k) s →
      m (insert i k) s ≤ (1 - c) * m k s + c * m k (insert i s))
    (k s : Finset ι) (hd : Disjoint k s) :
    let d := b - s.card - k.card * c
    (max (2 * m k s - d * u) 0) ^ 2 ≤ (d ^ 2 + k.card * c * (1 - c)) * u ^ 2 := by
  induction k using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, add_zero]
    have bound : 2 * m ∅ s - (b - s.card) * u ≤ |(b - s.card) * u| := by
      have h := base s
      rcases max_choice (b - s.card) 0 with e | e
      · rw [e] at h
        linarith only [h, le_abs_self ((b - s.card) * u)]
      · rw [e, zero_mul] at h
        linarith only [h, neg_le_abs ((b - s.card) * u)]
    rw [← mul_pow, ← sq_abs ((b - s.card) * u)]
    exact pow_le_pow_left₀ (le_max_right ..) (max_le bound (abs_nonneg _)) 2
  | @insert i k hi ih =>
    obtain ⟨hs, disj⟩ := Finset.disjoint_insert_left.mp hd
    let d := b - s.card - k.card * c
    have centered : 2 * m (insert i k) s - (d - c) * u ≤
        (1 - c) * (2 * m k s - d * u) + c * (2 * m k (insert i s) - (d - 1) * u) := by
      linarith only [step k i hi s hd]
    have part := positive_part_le hc hc' centered
    have left := ih s disj
    have right := ih (insert i s) (Finset.disjoint_insert_right.mpr ⟨hi, disj⟩)
    have child : b - (s.card + 1 : ℝ) - k.card * c = d - 1 := by
      unfold d
      ring
    have parent : b - s.card - (k.card + 1 : ℝ) * c = d - c := by
      unfold d
      ring
    rw [Finset.card_insert_of_notMem hs, Nat.cast_add, Nat.cast_one, child] at right
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, parent]
    refine (sq_le_mixture hc hc' (le_max_right ..) part).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hc'))
      (mul_le_mul_of_nonneg_left right hc)).trans_eq ?_
    unfold d
    ring

end OAI.NumberTheory.BSD.RADCOM.SplitVariance
