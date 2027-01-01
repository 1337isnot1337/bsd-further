/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.Basic

/-!
# Scalar tests for signs and smallness

A nonpositive term passes every nonnegative moderate scalar test. A positive
term passes them all only when it is small relative to the target. Testing
both signs of the scalar gives the corresponding criterion for absolute size.
-/

namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y a : K}

private theorem Much.test (h : x ≺ₐ[g] y) (hy : 0 ≤ y) (hc : a ≼ₐ[g] 1) :
    a * x ≤ y := by
  have bound : a * x ≼ₐ[g] x := by
    simpa only [one_mul] using hc.mul (Grow.refl x)
  have strict := (bound.trans_much h).abs_lt
  rw [abs_of_nonneg hy] at strict
  exact (le_abs_self _).trans strict.le

/-- Testing at zero recovers the sign of the target. For a positive input,
any power witnessing the reverse comparison fails the test after adding one. -/
public theorem signed_tests :
    ((x ≤ 0 ∨ x ≺ₐ[g] y) ∧ 0 ≤ y) ↔ ∀ c : K, 0 ≤ c → c ≼ₐ[g] 1 → c * x ≤ y := by
  constructor
  · rintro ⟨hx, hy⟩ c hc bound
    rcases hx with neg | small
    · exact (mul_nonpos_of_nonneg_of_nonpos hc neg).trans hy
    · exact small.test hy bound
  · intro test
    have hy : 0 ≤ y := by
      simpa only [zero_mul] using test 0 le_rfl (Grow.zero 1)
    refine ⟨?_, hy⟩
    rcases le_or_gt x 0 with neg | pos
    · exact .inl neg
    right
    rintro ⟨n, reverse⟩
    rw [abs_of_nonneg hy, abs_of_pos pos] at reverse
    have power : scale g ^ n ≼ₐ[g] 1 := by
      simpa only [one_pow] using (Grow.scale_self g).pow n
    have upper := test (scale g ^ n + 1)
      (add_nonneg (pow_nonneg (scale_pos g).le n) zero_le_one) (power.add .rfl)
    rw [add_mul, one_mul] at upper
    exact (not_lt_of_ge (upper.trans reverse)) (lt_add_of_pos_right _ pos)

/-- Testing both signs allows zero input even at a zero target. -/
public theorem small_tests :
    ((x = 0 ∨ x ≺ₐ[g] y) ∧ 0 ≤ y) ↔ ∀ c : K, c ≼ₐ[g] 1 → c * x ≤ y := by
  constructor
  · rintro ⟨hx, hy⟩ c bound
    rcases hx with zero | small
    · rw [zero, mul_zero]
      exact hy
    · exact small.test hy bound
  · intro test
    have magnitude : (|x| ≤ 0 ∨ |x| ≺ₐ[g] y) ∧ 0 ≤ y := by
      apply signed_tests.mpr
      intro c _ bound
      rcases abs_choice x with pos | neg
      · rw [pos]
        exact test c bound
      · rw [neg, mul_neg, ← neg_mul]
        exact test (-c) (by simpa only [Grow, abs_neg] using bound)
    simpa only [abs_nonpos_iff, Much, Grow, abs_abs] using magnitude

/-- Approximate order tests the excess over the right side against one. -/
public theorem almostLE_tests :
    x ≤ₐ[g] y ↔ ∀ c : K, 0 ≤ c → c ≼ₐ[g] 1 → c * (x - y) ≤ 1 := by
  rw [← signed_tests, and_iff_left zero_le_one, AlmostLE]
  rcases le_or_gt (x - y) 0 with neg | pos
  · rw [max_eq_right neg]
    exact iff_of_true (fun h => one_ne_zero h.eq_zero) (.inl neg)
  · rw [max_eq_left pos.le, or_iff_right pos.not_ge]

/-- The nonnegative moderate scalars are exactly the multipliers preserving
approximate order. An inadmissible nonzero scalar sends its inverse to one. -/
public theorem almost_mul_iff :
    (∀ x y : K, x ≤ₐ[g] y → a * x ≤ₐ[g] a * y) ↔ 0 ≤ a ∧ a ≼ₐ[g] 1 := by
  constructor
  · intro preserve
    by_cases zero : a = 0
    · subst a
      exact ⟨le_rfl, Grow.zero 1⟩
    have fails : ¬ a⁻¹ ≤ₐ[g] 0 := by
      intro h
      have impossible := preserve _ _ h
      rw [mul_inv_cancel₀ zero, mul_zero, AlmostLE, sub_zero, max_eq_left zero_le_one] at impossible
      exact impossible (Grow.refl 1)
    have inv : ¬ (a⁻¹ ≤ 0 ∨ a⁻¹ ≺ₐ[g] 1) := by
      intro h
      apply fails
      rw [almostLE_tests, ← signed_tests, sub_zero]
      exact ⟨h, zero_le_one⟩
    have pos : 0 < a⁻¹ := lt_of_not_ge fun h => inv (.inl h)
    have reverse : 1 ≼ₐ[g] a⁻¹ := by
      by_contra h
      exact inv (.inr h)
    refine ⟨(inv_pos.mp pos).le, ?_⟩
    simpa only [mul_one, mul_inv_cancel₀ zero] using (Grow.refl a).mul reverse
  · rintro ⟨ha, bound⟩ x y h
    apply almostLE_tests.mpr
    intro c hc moderate
    rw [← mul_sub, ← mul_assoc]
    apply almostLE_tests.mp h (c * a) (mul_nonneg hc ha)
    simpa only [one_mul] using moderate.mul bound

end OAI.NumberTheory.RankCircuits.Growth
