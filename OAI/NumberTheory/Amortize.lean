/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Affine bounds on unbounded sets

Nonnegativity of `a + t * b` for arbitrarily large `t` forces `0 ≤ b`.
On the ray `1 + t * k > 0`, changing coordinates to `-t / (1 + t * k)`
turns the upper bound `b ≤ k * a` into the same slope test.
-/

public section
namespace OAI.NumberTheory

/-- A negative slope would bound every test point from above. -/
theorem slope_nonneg_of_unbounded {S : Set ℝ} {a b : ℝ} (hu : ¬ BddAbove S)
    (h : ∀ t ∈ S, 0 ≤ a + t * b) : 0 ≤ b := by
  by_contra! hb
  apply hu
  refine ⟨a / (-b), ?_⟩
  intro t ht
  rw [le_div_iff₀ (neg_pos.mpr hb)]
  linarith only [h t ht]

/-- A bound that holds for every number of repetitions, up to a fixed cost, holds without it. -/
lemma le_of_amortized {x y : ℝ} (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + c) : x ≤ y := by
  let S := {t : ℝ | ∃ n : ℕ, 0 < n ∧ (n : ℝ) = t}
  have hu : ¬ BddAbove S := by
    refine not_bddAbove_iff.mpr fun M => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 M)
    have hpos : 0 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
    exact ⟨n, ⟨n, hpos, rfl⟩, (le_max_right _ _).trans_lt hn⟩
  apply sub_nonneg.mp
  apply slope_nonneg_of_unbounded (a := c) hu
  rintro _ ⟨n, hn, rfl⟩
  linarith only [h n hn]

private lemma affine_change_iff {t k a b : ℝ} (ht : 0 < 1 + t * k) :
    0 ≤ a + t * b ↔ 0 ≤ a + (-t / (1 + t * k)) * (k * a - b) := by
  have identity : a + t * b = (1 + t * k) * (a + (-t / (1 + t * k)) * (k * a - b)) := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ ht.ne']
    ring1
  rw [identity, mul_nonneg_iff_of_pos_left ht]

/-- A set of tests detects both slope bounds exactly when it is unbounded above
in both coordinates. The tests need not be dense or contain zero. -/
theorem affine_tests_iff {S : Set ℝ} {k : ℝ} (pos : ∀ t ∈ S, 0 < 1 + t * k) :
    (∀ a b : ℝ, (∀ t ∈ S, 0 ≤ a + t * b) ↔ 0 ≤ b ∧ b ≤ k * a ∧ 0 ≤ a) ↔
      ¬ BddAbove S ∧ ¬ BddAbove ((fun t => -t / (1 + t * k)) '' S) := by
  constructor
  · intro tests
    -- An upper bound M in either coordinate gives a counterexample of slope -1 there.
    constructor
    · rintro ⟨M, hM⟩
      have h := (tests M (-1)).mp (by
        intro t ht
        linarith only [hM ht])
      exact not_le_of_gt neg_one_lt_zero h.1
    · rintro ⟨M, hM⟩
      have h := (tests M (k * M + 1)).mp (by
        intro t ht
        apply (affine_change_iff (pos t ht)).mpr
        have bound : -t / (1 + t * k) ≤ M := hM (Set.mem_image_of_mem _ ht)
        linarith only [bound])
      exact (lt_add_one _).not_ge h.2.1
  · rintro ⟨forward, backward⟩ a b
    constructor
    · intro h
      have hb := slope_nonneg_of_unbounded forward h
      have gap : 0 ≤ k * a - b := by
        apply slope_nonneg_of_unbounded (a := a) backward
        rintro _ ⟨t, ht, rfl⟩
        exact (affine_change_iff (pos t ht)).mp (h t ht)
      refine ⟨hb, sub_nonneg.mp gap, ?_⟩
      -- A positive test point has negative coordinate at the other end.
      obtain ⟨t, ht, htpos⟩ := not_bddAbove_iff.mp forward 0
      have hneg := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htpos.le) (pos t ht).le
      exact ((affine_change_iff (pos t ht)).mp (h t ht)).trans
        (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hneg gap))
    · rintro ⟨hb, hba, ha⟩ t ht
      rcases le_total 0 t with hp | hn
      · exact add_nonneg ha (mul_nonneg hp hb)
      · apply (affine_change_iff (pos t ht)).mpr
        have hu := div_nonneg (neg_nonneg.mpr hn) (pos t ht).le
        exact add_nonneg ha (mul_nonneg hu (sub_nonneg.mpr hba))

/-- The rational tests outside the open unit interval suffice for both endpoints.
For the backward tests, `r = -1/q` has coordinate `1/(q-k)` even when `k = 0`. -/
theorem affine_exterior_iff {k a b : ℝ} (hk : 0 ≤ k) :
    (∀ r : ℚ, 0 < 1 + (r : ℝ) * k → r ≤ 0 ∨ 1 ≤ r → 0 ≤ a + (r : ℝ) * b) ↔
      0 ≤ b ∧ b ≤ k * a ∧ 0 ≤ a := by
  let S := (fun r : ℚ => (r : ℝ)) '' {r : ℚ | 0 < 1 + (r : ℝ) * k ∧ (r ≤ 0 ∨ 1 ≤ r)}
  have pos : ∀ t ∈ S, 0 < 1 + t * k := by
    rintro _ ⟨r, ⟨ht, _⟩, rfl⟩
    exact ht
  have forward : ¬ BddAbove S := by
    refine not_bddAbove_iff.mpr fun M => ?_
    obtain ⟨r, hr⟩ := exists_rat_gt (max 1 M)
    have hr1 : (1 : ℝ) < r := (le_max_left _ _).trans_lt hr
    have hp := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (zero_le_one.trans hr1.le) hk)
    have mem : (r : ℝ) ∈ S := ⟨r, ⟨hp, Or.inr (by exact_mod_cast hr1.le)⟩, rfl⟩
    exact ⟨r, mem, (le_max_right _ _).trans_lt hr⟩
  have backward : ¬ BddAbove ((fun t => -t / (1 + t * k)) '' S) := by
    refine not_bddAbove_iff.mpr fun M => ?_
    let L := max 1 M
    have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨q, hq, hclose⟩ := exists_rat_btwn (lt_add_of_pos_right k (one_div_pos.mpr hL))
    have hqpos := hk.trans_lt hq
    have hden : 1 + ((-q⁻¹ : ℚ) : ℝ) * k = (q : ℝ)⁻¹ * (q - k) := by
      rw [Rat.cast_neg, Rat.cast_inv, mul_sub, inv_mul_cancel₀ hqpos.ne', neg_mul, sub_eq_add_neg]
    have hp : 0 < 1 + ((-q⁻¹ : ℚ) : ℝ) * k := by
      rw [hden]
      exact mul_pos (inv_pos.mpr hqpos) (sub_pos.mpr hq)
    have hr : -q⁻¹ ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr (by exact_mod_cast hqpos.le))
    have mem : ((-q⁻¹ : ℚ) : ℝ) ∈ S := ⟨-q⁻¹, ⟨hp, Or.inl hr⟩, rfl⟩
    refine ⟨_, Set.mem_image_of_mem _ mem, (le_max_right 1 M).trans_lt ?_⟩
    change L < -((-q⁻¹ : ℚ) : ℝ) / (1 + ((-q⁻¹ : ℚ) : ℝ) * k)
    rw [lt_div_iff₀ hp, hden, Rat.cast_neg, Rat.cast_inv, neg_neg, mul_left_comm]
    have small : ((q : ℝ) - k) * L < 1 := (lt_div_iff₀ hL).mp (sub_lt_iff_lt_add'.mpr hclose)
    rw [mul_comm _ L] at small
    exact mul_lt_of_lt_one_right (inv_pos.mpr hqpos) small
  rw [← (affine_tests_iff pos).mpr ⟨forward, backward⟩ a b]
  constructor
  · rintro h _ ⟨r, ⟨hp, hr⟩, rfl⟩
    exact h r hp hr
  · intro h r hp hr
    exact h r ⟨r, ⟨hp, hr⟩, rfl⟩

end OAI.NumberTheory
