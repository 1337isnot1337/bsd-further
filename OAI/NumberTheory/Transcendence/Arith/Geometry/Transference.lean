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
open scoped Real Classical

variable {N B P R : ℕ} [NeZero N] {X I : Type} [Fintype X] [Fintype I]

private def kernel (B : ℕ) (y : ZMod N) := ∑ a : Fin B, stdAddChar y ^ a.val

private lemma kernel_le (B : ℕ) (y : ZMod N) : ‖kernel B y‖ ≤ B :=
  (norm_sum_le _ _).trans (by simp [norm_pow])

private lemma kernel_small (h : N ≤ B * R) {y : ZMod N}
    (hy : R < y.valMinAbs.natAbs) : 2 * ‖kernel B y‖ < B := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hb : (0 : ℝ) < B := by
    exact_mod_cast Nat.pos_of_mul_pos_right (lt_of_lt_of_le (NeZero.pos N) h)
  let t := (y.valMinAbs : ℝ)
  have ht : 2 * |t| ≤ N := by
    have hh := natAbs_valMinAbs_le y
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), mul_comm] at hh
    simpa [t] using (show (2 : ℝ) * y.valMinAbs.natAbs ≤ N by exact_mod_cast hh)
  have lower : 4 * |t| / N ≤ ‖stdAddChar y - 1‖ := by
    have eq : stdAddChar y = Complex.exp (Complex.I * ((2 * π * t / N : ℝ) : ℂ)) := by
      conv_lhs => rw [← coe_valMinAbs y, stdAddChar_coe]
      dsimp [t]; push_cast; ring_nf
    rw [eq, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos
      (by norm_num : (0 : ℝ) < 2)]
    have hx : |2 * π * t / N / 2| ≤ π / 2 := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
        abs_of_pos hn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      field_simp
      linarith
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hx)
      (by norm_num : (0 : ℝ) ≤ 2))
    rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
      abs_of_pos hn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp
    ring
  have upper : ‖kernel B y‖ * ‖stdAddChar y - 1‖ ≤ 2 := by
    rw [← norm_mul, kernel, Fin.sum_univ_eq_sum_range (fun a => stdAddChar y ^ a),
      geom_sum_mul]
    exact (norm_sub_le ..).trans (by simp [norm_pow]; norm_num)
  have hl : 4 / B < 4 * |t| / N := by
    have lt : (R : ℝ) < |t| := by
      simpa [t] using (show (R : ℝ) < y.valMinAbs.natAbs by exact_mod_cast hy)
    rw [div_lt_div_iff₀ hb hn]
    nlinarith [(show (N : ℝ) ≤ B * R by exact_mod_cast h)]
  by_contra! bad
  have := mul_lt_mul_of_pos_left (hl.trans_le lower) (show 0 < ‖kernel B y‖ by linarith)
  rw [← mul_div_assoc, div_lt_iff₀ hb] at this
  nlinarith

private lemma chars {J : Type} (s : Finset J) (f : J → ZMod N) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, map_add_eq_mul, ih]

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

private def lin (w : I → X → ZMod N) (u : I → ZMod N) : X → ZMod N := ∑ i, u i • w i

private lemma average (w : I → X → ZMod N) (t f : X → ZMod N)
    (ht : (∀ i, f ⬝ᵥ w i = 0) → f ⬝ᵥ t = 0) :
    (∑ u, stdAddChar (f ⬝ᵥ (t + lin w u))) = ∑ u, stdAddChar (f ⬝ᵥ lin w u) := by
  simp_rw [dotProduct_add, map_add_eq_mul, ← Finset.mul_sum]
  by_cases hw : ∀ i, f ⬝ᵥ w i = 0
  · rw [ht hw, map_zero_eq_one, one_mul]
  obtain ⟨i, hi⟩ := not_forall.mp hw
  simp only [lin, dotProduct_sum, dotProduct_smul, smul_eq_mul, chars]
  rw [← Fintype.prod_sum (fun i (j : ZMod N) => stdAddChar (j * (f ⬝ᵥ w i)))]
  rw [Finset.prod_eq_zero (mem_univ i) ?_, mul_zero]
  rw [sum_mulShift _ (isPrimitive_stdAddChar N), ite_eq_right hi, Nat.cast_zero]

private lemma concentrated (w : I → X → ZMod N) (t : X → ZMod N)
    (ht : ∀ f : X → ℤ, (∀ x, |f x| ≤ (P : ℤ) * (B - 1 : ℕ)) →
      (∀ i, (fun x => (f x : ZMod N)) ⬝ᵥ w i = 0) →
      (fun x => (f x : ZMod N)) ⬝ᵥ t = 0) :
    (∑ u, energy B P (t + lin w u)) = ∑ u, energy B P (lin w u) := by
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
  have bound (u) : 2 ^ P * energy B P (t + lin w u) < energy B P (0 : X → ZMod N) := by
    apply small h hp
    simpa only [lin, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using bad u
  have strict := Finset.sum_lt_sum_of_nonempty univ_nonempty (fun u _ => bound u)
  rw [← Finset.mul_sum, concentrated w t ht, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at strict
  apply strict.not_ge
  refine mul_le_mul ?_ ?_ (energy_nonneg B P _) (by positivity)
  · exact_mod_cast (show Fintype.card (I → ZMod N) ≤ 2 ^ P by
      simpa [Fintype.card_fun, ZMod.card] using size)
  · simpa [lin] using Finset.single_le_sum
      (f := fun u => energy B P (lin w u)) (fun _ _ => energy_nonneg B P _) (mem_univ 0)

end OAI.NumberTheory.Transcendence.Arith
