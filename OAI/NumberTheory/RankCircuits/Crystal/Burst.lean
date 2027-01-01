/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck

structure Burst where
  q : ℕ
  tr : ℤ
  hasse : tr ^ 2 + 1 ≤ 4 * (q : ℤ)

namespace Burst
variable (b : Burst)

abbrev Order := QuadraticAlgebra ℤ (-(b.q : ℤ)) b.tr
abbrev gen : b.Order := QuadraticAlgebra.omega

def root : ℂ := ⟨b.tr / 2, Real.sqrt (4 * b.q - b.tr ^ 2) / 2⟩

lemma hasse' : 1 ≤ 4*(b.q : ℝ)-b.tr^2 := by
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast b.hasse

lemma q_pos : 0 < b.q := by
  have := b.hasse
  have := sq_nonneg b.tr
  omega

lemma root_root :
    b.root*b.root = -(b.q : ℤ) • (1:ℂ) + b.tr • b.root := by
  apply Complex.ext <;> simp [root]
  · linarith [Real.sq_sqrt (show 0 ≤ 4*(b.q : ℝ)-b.tr^2 by linarith [b.hasse'])]
  · ring

def cast : b.Order →+* ℂ := (QuadraticAlgebra.lift ⟨b.root, b.root_root⟩).toRingHom

lemma cast_apply (x : b.Order) :
    b.cast x = x.re + x.im * b.root := by
  change x.re • (1:ℂ) + x.im • b.root = _
  simp

@[simp] lemma cast_gen : b.cast b.gen = b.root := by simp [cast_apply, gen]

@[simp] lemma cast_star (x : b.Order) :
    b.cast (star x) = star (b.cast x) := by
  apply Complex.ext <;> simp [cast_apply, root]
  ring

lemma order_norm (x : b.Order) :
    ((QuadraticAlgebra.norm x : ℤ) : ℝ) = ‖b.cast x‖ ^ 2 := by
  have h : ((QuadraticAlgebra.norm x : ℤ) : b.Order) = x * star x := by
    exact QuadraticAlgebra.algebraMap_norm_eq_mul_star x
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_intCast, ← map_intCast b.cast, h, map_mul, cast_star]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

def size (x : b.Order) : ℕ := (QuadraticAlgebra.norm x).toNat

lemma size_int (x : b.Order) : (b.size x : ℤ) = QuadraticAlgebra.norm x :=
  Int.toNat_of_nonneg (by
    apply Int.cast_nonneg_iff (R:=ℝ) |>.mp
    rw [order_norm]
    exact sq_nonneg _)

lemma size_formula (x : b.Order) :
    (b.size x : ℤ) = x.re ^ 2 + b.tr * x.re * x.im + b.q * x.im ^ 2 := by
  rw [size_int, QuadraticAlgebra.norm_def]
  ring

/-- Completing the square in each coordinate leaves a factor of
`4 * q - tr ^ 2` on the other square. The Hasse bound makes this factor at least one. -/
lemma coeff_sq_le (x : b.Order) :
    x.re ^ 2 ≤ 4 * (b.q : ℤ) * b.size x ∧ x.im ^ 2 ≤ 4 * (b.size x : ℤ) := by
  rw [size_formula]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right b.hasse (sq_nonneg x.re),
      sq_nonneg (b.tr * x.re + 2 * (b.q : ℤ) * x.im)]
  · linarith only [mul_le_mul_of_nonneg_right b.hasse (sq_nonneg x.im),
      sq_nonneg (2 * x.re + b.tr * x.im)]

lemma eq_zero_of_size_eq_zero {x : b.Order} (h : b.size x = 0) : x = 0 := by
  obtain ⟨re, im⟩ := b.coeff_sq_le x
  rw [h, Nat.cast_zero, mul_zero] at re im
  ext
  · exact sq_eq_zero_iff.mp (le_antisymm re (sq_nonneg _))
  · exact sq_eq_zero_iff.mp (le_antisymm im (sq_nonneg _))

lemma size_real (x : b.Order) : (b.size x : ℝ) = ‖b.cast x‖ ^ 2 := by
  rw [← order_norm, ← b.size_int x, Int.cast_natCast]

@[simp] lemma size_gen : b.size b.gen = b.q := by
  apply Int.natCast_inj.mp
  simp [size_int, QuadraticAlgebra.norm_def, gen]

lemma root_im : 1/2 ≤ b.root.im :=
  div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr b.hasse') (by norm_num)

lemma root_norm : ‖b.root‖ = Real.sqrt b.q := by
  rw [← b.size_gen, b.size_real, b.cast_gen]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

lemma size_star (x : b.Order) : b.size (star x) = b.size x := by simp [size]

lemma dense (z : ℂ) :
    ∃ x, ‖z - b.cast x‖ ≤ 1 + Real.sqrt b.q := by
  have pos : b.root.im ≠ 0 := by linarith [b.root_im]
  let u := z.im / b.root.im
  let v := z.re - u*b.root.re
  have e : z = v + u*b.root := by
    apply Complex.ext
    · simp [v]
    · simp [u, pos]
  refine ⟨⟨⌊v⌋, ⌊u⌋⟩, ?_⟩
  have h : z - b.cast ⟨⌊v⌋,⌊u⌋⟩ =
      (Int.fract v : ℝ) + (Int.fract u : ℝ) * b.root := by
    rw [e, cast_apply]; simp only [Int.fract, Complex.ofReal_sub, Complex.ofReal_intCast]; ring
  rw [h]
  refine le_trans (norm_add_le ..) ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Int.fract_nonneg _), Real.norm_of_nonneg (Int.fract_nonneg _), root_norm]
  exact add_le_add (Int.fract_lt_one _).le
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Int.fract_lt_one _).le)
