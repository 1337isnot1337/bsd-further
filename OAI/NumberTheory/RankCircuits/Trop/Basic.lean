/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.Defs

/-! Elementary properties of coarse comparison. -/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K]

/-- Size assigned to scale parameter `g`. -/
def scale (g : K) := max 2 |g|

variable [IsStrictOrderedRing K] {x y z w g g' : K}

omit [IsStrictOrderedRing K] in
theorem two_le_scale (g : K) : 2 ≤ scale g := le_max_left _ _
theorem scale_pos (g : K) : 0 < scale g := lt_of_lt_of_le zero_lt_two (two_le_scale g)

omit [IsStrictOrderedRing K] in
/-- To prove closure under addition, it suffices to preserve `P` when adding
a term of no greater absolute value to a term satisfying `P`. -/
theorem add_of_dominant (P : K → Prop) (hx : P x) (hy : P y)
    (step : ∀ {a b : K}, |a| ≤ |b| → P b → P (a + b)) : P (x + y) := by
  rcases le_total |x| |y| with h | h
  · exact step h hy
  · rw [add_comm]
    exact step h hx

namespace Grow

omit [IsStrictOrderedRing K] in
theorem of_abs_le (h : |x| ≤ |y|) : x ≼ₐ[g] y := ⟨0, by simpa using h⟩

omit [IsStrictOrderedRing K] in
theorem refl (x : K) : x ≼ₐ[g] x := of_abs_le le_rfl

omit [IsStrictOrderedRing K] in
theorem rfl : x ≼ₐ[g] x := refl x

theorem trans (h : x ≼ₐ[g] y) (h' : y ≼ₐ[g] z) : x ≼ₐ[g] z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, hm.trans ?_⟩
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (scale_pos g).le _)

theorem zero (y : K) : 0 ≼ₐ[g] y := of_abs_le <| by simp

theorem eq_zero (h : x ≼ₐ[g] 0) : x = 0 := by
  obtain ⟨_, h⟩ := h; simpa using h

theorem nonzero (h : x ≼ₐ[g] y) (hx : x ≠ 0) : y ≠ 0 := by
  intro e; subst y; exact hx h.eq_zero

theorem mul (h : x ≼ₐ[g] y) (h' : z ≼ₐ[g] w) : x*z ≼ₐ[g] y*w := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, ?_⟩
  rw [abs_mul, abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul hm hn (abs_nonneg z) ((abs_nonneg x).trans hm)

theorem pow (h : x ≼ₐ[g] y) (n : ℕ) : x^n ≼ₐ[g] y^n := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m * n, ?_⟩
  rw [abs_pow, abs_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) hm n

/-- A single power of the larger scale bounds the smaller one. -/
theorem of_scale_le (h : scale x ≤ scale g) : scale x ≼ₐ[g] 1 := by
  refine ⟨1, ?_⟩
  rwa [abs_of_pos (scale_pos x), pow_one, abs_one, mul_one]

/-- The scale is moderate relative to itself. -/
theorem scale_self (g : K) : scale g ≼ₐ[g] 1 := of_scale_le le_rfl

theorem scale_two (g : K) : scale 2 ≼ₐ[g] 1 :=
  of_scale_le (by simp [scale])

theorem mono_scale (h : x ≼ₐ[g] y) (hs : scale g ≼ₐ[g'] 1) : x ≼ₐ[g'] y := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := hs
  rw [abs_of_pos (scale_pos g), abs_one, mul_one] at hm
  -- Each of the n factors of scale g costs at most m powers of scale g'.
  refine ⟨m * n, hn.trans ?_⟩
  rw [pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (scale_pos g).le hm n) (abs_nonneg y)

theorem weaken (h : x ≼ y) : x ≼ₐ[g] y :=
  h.mono_scale (scale_two g)

theorem add_of_abs_le (h : |x| ≤ |y|) : x+y ≼ₐ[g] y := by
  refine ⟨1, ?_⟩; rw [pow_one]
  apply (abs_add_le x y).trans
  apply (add_le_add_left h _).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (two_le_scale g) (abs_nonneg y)

theorem add (h : x ≼ₐ[g] z) (h' : y ≼ₐ[g] z) : x+y ≼ₐ[g] z := by
  refine add_of_dominant (· ≼ₐ[g] z) h h' ?_
  intro a b hab hb
  exact (add_of_abs_le hab).trans hb

theorem nsmul (x : K) (n : ℕ) : n • x ≼ₐ[g] x := by
  induction n with
  | zero => simpa using (zero (g := g) x)
  | succ n ih => simpa only [succ_nsmul] using ih.add rfl

/-- A natural number has at most the size of `1`, since it is a sum of copies of `1`. -/
theorem natCast (n : ℕ) : (n : K) ≼ₐ[g] 1 := by
  simpa using nsmul (g := g) (1 : K) n

/-- Dividing by a number that is at least `1` does not increase the size. -/
theorem div_of_one_le (h : 1 ≤ y) : x / y ≼ₐ[g] x := by
  apply of_abs_le
  rw [abs_div]
  exact div_le_self (abs_nonneg x) (h.trans (le_abs_self y))

end Grow

omit [IsStrictOrderedRing K] in
theorem Much.abs_lt (h : x ≺ₐ[g] y) : |x| < |y| := lt_of_not_ge fun e => h (.of_abs_le e)

omit [IsStrictOrderedRing K] in
theorem Much.grow (h : x ≺ₐ[g] y) : x ≼ₐ[g] y := .of_abs_le h.abs_lt.le

theorem Much.nonzero (h : x ≺ₐ[g] y) : y ≠ 0 := fun e => h (e ▸ Grow.zero x)

theorem Grow.trans_much (h : x ≼ₐ[g] y) (h' : y ≺ₐ[g] z) : x ≺ₐ[g] z :=
  fun e => h' (e.trans h)

theorem Much.trans_grow (h : x ≺ₐ[g] y) (h' : y ≼ₐ[g] z) : x ≺ₐ[g] z :=
  fun e => h (h'.trans e)

theorem Much.trans (h : x ≺ₐ[g] y) (h' : y ≺ₐ[g] z) : x ≺ₐ[g] z := h.trans_grow h'.grow

theorem Much.add (h : x ≺ₐ[g] z) (h' : y ≺ₐ[g] z) : x+y ≺ₐ[g] z := by
  refine add_of_dominant (· ≺ₐ[g] z) h h' ?_
  intro a b hab hb
  exact (Grow.add_of_abs_le hab).trans_much hb

end OAI.NumberTheory.RankCircuits.Growth
