/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Transference on a finite cyclic group

A power of the Dirichlet kernel concentrates at zero. Its squared norm
has the same sum on two translates of a subgroup if the translation
annihilates all short characters trivial on that subgroup.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open ZMod AddChar Finset
open scoped Real Classical Matrix

variable {N B P R : ℕ} [NeZero N] {X I : Type} [Fintype X] [Fintype I]

private def kernel (B : ℕ) (y : ZMod N) := ∑ a : Fin B, stdAddChar y ^ a.val

private lemma kernel_le (B : ℕ) (y : ZMod N) : ‖kernel B y‖ ≤ B :=
  (norm_sum_le _ _).trans (by simp [norm_pow])

-- Jordan's inequality bounds the chord in terms of the shortest representative.
private lemma chord_lower (y : ZMod N) :
    4 * (y.valMinAbs.natAbs : ℝ) ≤ N * ‖stdAddChar y - 1‖ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  let θ := π * (y.valMinAbs : ℝ) / N
  have angle : |θ| = π * y.valMinAbs.natAbs / N := by
    dsimp [θ]
    rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos Real.pi_pos, Nat.cast_natAbs, Int.cast_abs]
  have half : |θ| ≤ π / 2 := by
    rw [angle, div_le_div_iff₀ hn zero_lt_two, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    exact_mod_cast (Nat.le_div_iff_mul_le zero_lt_two).mp (natAbs_valMinAbs_le y)
  have phase : stdAddChar y = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
    conv_lhs => rw [← coe_valMinAbs y, stdAddChar_coe]
    dsimp [θ]
    push_cast
    ring_nf
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ two_ne_zero,
    Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  have jordan := Real.mul_abs_le_abs_sin half
  rw [angle] at jordan
  field_simp at jordan
  linarith only [jordan]

private lemma kernel_small (h : N ≤ B * R) {y : ZMod N}
    (hy : R < y.valMinAbs.natAbs) : 2 * ‖kernel B y‖ < B := by
  have hb : 0 < B := Nat.pos_of_mul_pos_right ((NeZero.pos N).trans_le h)
  have upper : ‖kernel B y‖ * ‖stdAddChar y - 1‖ ≤ 2 := by
    rw [← norm_mul, kernel, Fin.sum_univ_eq_sum_range (fun a => stdAddChar y ^ a),
      geom_sum_mul]
    exact (norm_sub_le ..).trans (by norm_num [norm_pow])
  have hd : (0 : ℝ) < y.valMinAbs.natAbs := by exact_mod_cast Nat.zero_lt_of_lt hy
  apply (mul_lt_mul_iff_left₀ hd).mp
  calc
    2 * ‖kernel B y‖ * y.valMinAbs.natAbs ≤ N := by
      linarith only [mul_le_mul_of_nonneg_left (chord_lower y) (norm_nonneg (kernel B y)),
        mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α := ℝ) N)]
    _ < B * (y.valMinAbs.natAbs : ℝ) := by
      exact_mod_cast h.trans_lt (Nat.mul_lt_mul_of_pos_left hy hb)

private lemma chars {J : Type} (s : Finset J) (f : J → ZMod N) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) :=
  map_prod stdAddChar.toMonoidHom (fun i => Multiplicative.ofAdd (f i)) s

-- Pair the two kernel terms before taking powers. Each difference has size at most B - 1.
private lemma kernel_energy (B : ℕ) (y : ZMod N) :
    (‖kernel B y‖ : ℂ) ^ 2 = ∑ a : Fin B × Fin B,
      stdAddChar (((a.1.val : ZMod N) - (a.2.val : ZMod N)) * y) := by
  rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, kernel,
    map_sum, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  simp only [sub_mul, ← nsmul_eq_mul]
  simp only [sub_eq_add_neg, map_add_eq_mul, map_neg_eq_conj, map_nsmul_eq_pow]

private def energy (B P : ℕ) (z : X → ZMod N) : ℝ :=
  (∏ x, ‖kernel B (z x)‖ ^ 2) ^ P

private lemma energy_nonneg (B P : ℕ) (z : X → ZMod N) : 0 ≤ energy B P z :=
  pow_nonneg (prod_nonneg fun _ _ => sq_nonneg _) _

private def freq (a : X → Fin P → Fin B × Fin B) (x : X) : ℤ :=
  ∑ i, (((a x i).1.val : ℤ) - (a x i).2.val)

omit [Fintype X] in
private lemma freq_le (a : X → Fin P → Fin B × Fin B) (x : X) :
    |freq a x| ≤ (P : ℤ) * (B - 1 : ℕ) := by
  unfold freq
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ ((B - 1 : ℕ) : ℤ) ?_).trans_eq (by simp)
  intro i _
  rw [abs_le]
  omega

private lemma expansion (B P : ℕ) (z : X → ZMod N) :
    (energy B P z : ℂ) = ∑ a : X → Fin P → Fin B × Fin B,
      stdAddChar ((fun x => (freq a x : ZMod N)) ⬝ᵥ z) := by
  rw [energy, ← Finset.prod_pow]
  simp only [Complex.ofReal_prod, Complex.ofReal_pow, kernel_energy, Fintype.sum_pow,
    Fintype.prod_sum]
  simp only [dotProduct, freq, Int.cast_sum, Int.cast_sub,
    Int.cast_natCast, Finset.sum_mul, chars]

private lemma average (w : Matrix I X (ZMod N)) (t f : X → ZMod N)
    (ht : (∀ i, f ⬝ᵥ w i = 0) → f ⬝ᵥ t = 0) :
    (∑ u, stdAddChar (f ⬝ᵥ (t + u ᵥ* w))) = ∑ u, stdAddChar (f ⬝ᵥ (u ᵥ* w)) := by
  simp_rw [dotProduct_add, map_add_eq_mul, ← Finset.mul_sum]
  by_cases hs : ∑ u, stdAddChar (f ⬝ᵥ (u ᵥ* w)) = 0
  · rw [hs, mul_zero]
  -- Shifting coefficient i by one preserves the sum. A nonzero sum forces the phase to be one.
  have hw (i) : f ⬝ᵥ w i = 0 := by
    have shift := Equiv.sum_comp (Equiv.addLeft (Pi.single i 1 : I → ZMod N))
      (fun u => stdAddChar (f ⬝ᵥ (u ᵥ* w)))
    simp only [Equiv.coe_addLeft, Matrix.add_vecMul, Matrix.single_one_vecMul,
      dotProduct_add, map_add_eq_mul, ← Finset.mul_sum, mul_eq_right₀ hs] at shift
    exact injective_stdAddChar (shift.trans (map_zero_eq_one _).symm)
  rw [ht hw, map_zero_eq_one, one_mul]

private lemma concentrated (w : Matrix I X (ZMod N)) (t : X → ZMod N)
    (ht : ∀ f : X → ℤ, (∀ x, |f x| ≤ (P : ℤ) * (B - 1 : ℕ)) →
      (∀ i, (fun x => (f x : ZMod N)) ⬝ᵥ w i = 0) →
      (fun x => (f x : ZMod N)) ⬝ᵥ t = 0) :
    (∑ u, energy B P (t + u ᵥ* w)) = ∑ u, energy B P (u ᵥ* w) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, expansion]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (I → ZMod N)))]
  exact Finset.sum_congr rfl fun a _ => average w t _ (ht (freq a) (freq_le a))

private lemma small (h : N ≤ B * R) (hp : 0 < P) {z : X → ZMod N}
    (hz : ∃ x, R < (z x).valMinAbs.natAbs) :
    2 ^ P * energy B P z < energy B P (0 : X → ZMod N) := by
  obtain ⟨x, hx⟩ := hz
  have hb : 0 < B := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (NeZero.pos N) h)
  have zero : ‖kernel B (0 : ZMod N)‖ = B := by simp [kernel]
  have drop : 2 * ‖kernel B (z x)‖ ^ 2 < (B : ℝ) ^ 2 := by
    rw [sq, ← mul_assoc, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (kernel_small h hx) (kernel_le B (z x))
      (by positivity) (by positivity)
  unfold energy
  rw [← mul_pow]
  refine pow_lt_pow_left₀ ?_ (mul_nonneg (by norm_num) (prod_nonneg fun _ _ => sq_nonneg _)) hp.ne'
  simp only [Pi.zero_apply, zero]
  rw [← mul_prod_erase _ _ (mem_univ x), ← mul_assoc,
    ← mul_prod_erase _ (fun _ : X => (B : ℝ) ^ 2) (mem_univ x)]
  refine mul_lt_mul_of_lt_of_le_of_nonneg_of_pos drop ?_ (by positivity)
    (prod_pos fun _ _ => by positivity)
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (kernel_le B (z i)) 2

/-- Proximity to a linear combination with coefficients modulo N. -/
public theorem approximate (w : I → X → ZMod N) (t : X → ZMod N)
    (h : N ≤ B * R) (hp : 0 < P) (size : N ^ Fintype.card I ≤ 2 ^ P)
    (ht : ∀ f : X → ℤ, (∀ x, |f x| ≤ (P : ℤ) * (B - 1 : ℕ)) →
      (∀ i, (fun x => (f x : ZMod N)) ⬝ᵥ w i = 0) →
      (fun x => (f x : ZMod N)) ⬝ᵥ t = 0) :
    ∃ u : I → ZMod N, ∀ x, (t x + ∑ i, u i * w i x).valMinAbs.natAbs ≤ R := by
  classical
  by_contra! bad
  let W := Matrix.of w
  have bound (u) : 2 ^ P * energy B P (t + u ᵥ* W) < energy B P (0 : X → ZMod N) :=
    small h hp (bad u)
  have strict := Finset.sum_lt_sum_of_nonempty univ_nonempty (fun u _ => bound u)
  rw [← Finset.mul_sum, concentrated W t ht, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at strict
  apply strict.not_ge
  refine mul_le_mul ?_ ?_ (energy_nonneg B P _) (by positivity)
  · exact_mod_cast (show Fintype.card (I → ZMod N) ≤ 2 ^ P by
      simpa [Fintype.card_fun, ZMod.card] using size)
  · simpa using Finset.single_le_sum
      (f := fun u => energy B P (u ᵥ* W)) (fun _ _ => energy_nonneg B P _) (mem_univ 0)

end OAI.NumberTheory.Transcendence.Arith
