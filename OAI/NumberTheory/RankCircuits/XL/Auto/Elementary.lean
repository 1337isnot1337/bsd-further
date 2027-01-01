/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Auto.GL2
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Elementary factorization of SL₂ over rings of stable range one
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

namespace GL2

variable {R : Type*} [CommRing R]
variable (u : Rˣ) (x : R)

lemma upper_pow (n : ℕ) : upper x ^ n = upper (n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← upper_add, Nat.cast_succ, add_mul, one_mul]

lemma lower_pow (n : ℕ) : lower x ^ n = lower (n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← lower_add, Nat.cast_succ, add_mul, one_mul]

lemma turn_mul_upper : turn * upper x = lower (-x) * turn := by ext <;> simp

lemma turn_mul_lower : turn * lower x = upper (-x) * turn := by ext <;> simp

lemma diagA_mul_upper :
    diagA u * upper x = upper (u * x) * diagA u := by ext <;> simp

lemma upper_mul_diagD :
    upper x * diagD u = diagD u * upper (u * x) := by ext <;> simp [mul_comm]

lemma diagD_mul_upper :
    diagD u * upper x = upper (↑(u⁻¹) * x) * diagD u := by simp [upper_mul_diagD]

lemma commute_diagA_diagD (v : Rˣ) :
    Commute (diagA u) (diagD v) := by
  unfold Commute SemiconjBy
  ext <;> simp

lemma ext_of_acd {g h : GL2 R} (hc : IsUnit g.c) (a : g.a = h.a)
    (c : g.c = h.c) (d : g.d = h.d) (e : det g = det h) :
    g = h := by
  refine GL2.ext a ?_ c d
  apply hc.mul_right_cancel
  have := congrArg Units.val e
  simpa [val_det, ← a, ← c, ← d] using this

variable (g : GL2 R)

lemma factor_of_c (hc : IsUnit g.c) (h : det g = 1) :
    ∃ x y, g = upper x * lower g.c * upper y := by
  obtain ⟨x,hx⟩ := hc.dvd (a := g.a - 1)
  obtain ⟨y,hy⟩ := hc.dvd (a := g.d - 1)
  refine ⟨x,y,ext_of_acd hc ?_ ?_ ?_ ?_⟩
  · simp; linear_combination hx
  · simp
  · simp; linear_combination hy
  · simp [h]

lemma units_of_c_zero (hc : g.c = 0) : IsUnit g.a ∧ IsUnit g.d := by
  simpa [hc] using g.unit

/-- Bass stable range one is equivalent to elementary factorization with
a unit middle entry and a lower shift congruent to one modulo the original
lower left entry. -/
theorem stable_iff_factor :
    (∀ a b : R, IsCoprime a b → ∃ t : R, IsUnit (a + t * b)) ↔
      ∀ g : GL2 R, det g = 1 → ∃ w x y z : R,
        g.c ∣ w - 1 ∧ IsUnit y ∧ lower w * g = upper x * lower y * upper z := by
  constructor
  · intro stable g hg
    have hdet : g.a * g.d - g.b * g.c = 1 := congrArg Units.val hg
    have column : IsCoprime g.a g.c := by
      refine ⟨g.d, -g.b, ?_⟩
      linear_combination hdet
    -- The sum is coprime to both entries of the column.
    have pair : IsCoprime (g.a + g.c) (g.a * g.c) := by
      apply IsCoprime.mul_right
      · simpa using column.symm.mul_add_right_left 1
      · simpa using column.add_mul_right_left 1
    obtain ⟨t, ht⟩ := stable _ _ pair
    let w := 1 + t * g.c
    have pivot : IsUnit (lower w * g).c := by
      rw [mul_c, lower_c, lower_d, one_mul]
      convert ht using 1
      unfold w
      ring
    obtain ⟨x, z, eq⟩ := factor_of_c _ pivot (by simp [hg])
    exact ⟨w, x, _, z, by simp [w], pivot, eq⟩
  · rintro factor a b ⟨u, v, huv⟩
    -- Complete the column (b, a) so its shifted lower entry is a + w * b.
    have hdet : b * v - (-u) * a = 1 := by
      linear_combination huv
    let g : GL2 R := ⟨b, -u, a, v, hdet.symm ▸ isUnit_one⟩
    have hg : det g = 1 := Units.ext hdet
    obtain ⟨w, x, y, z, _, hy, eq⟩ := factor g hg
    have entry : a + w * b = y := by
      simpa [g, add_comm] using congrArg GL2.c eq
    exact ⟨w, entry.symm ▸ hy⟩

/-- Repetition of powers gives stable range one even for finite rings
with zero divisors. -/
theorem stable_of_finite [Finite R] (a b : R) (hab : IsCoprime a b) :
    ∃ t : R, IsUnit (a + t * b) := by
  obtain ⟨m, n, hmn, repeatPow⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => a ^ i) (fun _ => Set.mem_univ _)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmn)
  rw [Nat.add_right_comm m 1 k, pow_succ, pow_add, mul_assoc] at repeatPow
  -- The candidate is b modulo a, and multiplying it by a^m gives a^(m+1).
  let t := 1 - a ^ k * a
  have coprime : IsCoprime (a + t * b) a := by
    have eq : a + t * b = b + (1 - a ^ k * b) * a := by
      unfold t
      ring
    rw [eq]
    exact hab.symm.add_mul_right_left _
  refine ⟨t, coprime.pow_right.isUnit_of_dvd (y := a ^ (m + 1)) ?_⟩
  refine ⟨a ^ m, ?_⟩
  rw [pow_succ]
  unfold t
  linear_combination -b * repeatPow

/-- Right multiplication by a diagonal matrix normalizes the determinant
without changing the first column. -/
lemma exists_lower_isUnit_c_of_stable
    (stable : ∀ a b : R, IsCoprime a b → ∃ t : R, IsUnit (a + t * b)) :
    ∃ w : R, IsUnit (lower w * g).c := by
  obtain ⟨w, x, y, z, _, hy, eq⟩ :=
    stable_iff_factor.mp stable (g * diagD (det g)⁻¹) (by simp)
  have entry : (lower w * g).c = y := by
    simpa only [mul_c, mul_a, diagD_a, diagD_c, upper_c, upper_d, upper_a, lower_c,
      zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] using congrArg GL2.c eq
  exact ⟨w, entry.symm ▸ hy⟩

variable [IsLocalRing R]

lemma stable_of_local (a b : R) (hab : IsCoprime a b) :
    ∃ t : R, IsUnit (a + t * b) := by
  by_cases ha : IsUnit a
  · exact ⟨0, by simpa⟩
  obtain ⟨u, v, eq⟩ := hab
  have hb : IsUnit b := by
    have unit : IsUnit (u * a + v * b) := by
      rw [eq]
      exact isUnit_one
    have factors : IsUnit v ∧ IsUnit b := by
      simpa [ha] using IsLocalRing.isUnit_or_isUnit_of_isUnit_add unit
    exact factors.2
  have sum : IsUnit (-a + (a + b)) := by simpa
  refine ⟨1, ?_⟩
  simpa [ha] using IsLocalRing.isUnit_or_isUnit_of_isUnit_add sum

lemma units_or :
    (IsUnit g.a ∧ IsUnit g.d) ∨ (IsUnit g.b ∧ IsUnit g.c) := by
  have u := g.unit
  rw [sub_eq_add_neg] at u
  simpa using IsLocalRing.isUnit_or_isUnit_of_isUnit_add u

lemma isUnit_a_or_c : IsUnit g.a ∨ IsUnit g.c :=
  g.units_or.imp And.left And.right

lemma exists_lower_isUnit_c :
    ∃ x : R, IsUnit (lower x * g).c :=
  g.exists_lower_isUnit_c_of_stable stable_of_local

lemma factor_SL (h : det g = 1) :
    ∃ w x y z, g = lower w * (upper x * lower y * upper z) := by
  obtain ⟨w, x, y, z, _, _, eq⟩ := stable_iff_factor.mp stable_of_local g h
  refine ⟨-w, x, y, z, ?_⟩
  rw [lower_neg, ← eq, inv_mul_cancel_left]

/-- Subgroup containing the elementary matrices contains SL₂. -/
lemma SL_mem (h : det g = 1) (H : Subgroup (GL2 R))
    (u : ∀ x, upper x ∈ H) (l : ∀ x, lower x ∈ H) :
    g ∈ H := by
  obtain ⟨w,x,y,z,rfl⟩ := factor_SL g h
  exact H.mul_mem (l w) (H.mul_mem (H.mul_mem (u x) (l y)) (u z))

lemma mem_of_diagA (H : Subgroup (GL2 R))
    (u : ∀ x, upper x ∈ H) (l : ∀ x, lower x ∈ H)
    (a : diagA (det g) ∈ H) : g ∈ H := by
  have m := SL_mem ((diagA (det g))⁻¹ * g) (by simp) H u l
  simpa using H.mul_mem a m

end GL2

end OAI.NumberTheory.RankCircuits.XL.Auto
