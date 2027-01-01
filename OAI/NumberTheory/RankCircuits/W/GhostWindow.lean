/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Coil

/-! # Unilateral windows of bilateral ghost sequences -/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.W

open OAI.NumberTheory.BSD.RADCOM.Dusk.Coil

/-- The unilateral sequence starting at the integer index `j`. -/
@[expose] def window {A : Type*} (j : ℤ) (x : ℤ → A) (n : ℕ) := x (j + n)

variable (p : Nat.Primes)
variable {A : Type*} [NormedCommRing A]

/-- shift on ghost sequences -/
@[expose] def shift (i : ℤ) : (ℤ → A) →+* (ℤ → A) where
  toFun x j := x (j + i)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable [NormedAlgebra (Cp p) A]

/-- arithmetic differential on nonprojected ghost sequences -/
@[expose] def delta (x : ℤ → A) : ℤ → A :=
  (p.val : Cp p)⁻¹ • (x - shift (-1) x ^ p.val)

lemma delta_spec (x : ℤ → A) :
    (p.val : ℤ → A) * delta p x = x - shift (-1) x ^ p.val := by
  rw [delta, ← map_natCast (algebraMap (Cp p) (ℤ → A)), ← Algebra.smul_def,
    smul_smul, mul_inv_cancel₀ (p_unit p).ne_zero, one_smul]

lemma delta_shift (i : ℤ) (x : ℤ → A) :
    delta p (shift i x) = shift i (delta p x) := by
  ext j
  simp [delta, shift, add_right_comm j i]

lemma delta_zero : delta p (0 : ℤ → A) = 0 := by
  simp [delta, p.property.ne_zero]

lemma delta_one : delta p (1 : ℤ → A) = 0 := by simp [delta]

lemma delta_add (x y : ℤ → A) :
    delta p (x + y) = delta p x + delta p y -
      shift (-1) (∑ i ∈ Finset.Ioo 0 p.val,
        x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val : ℕ) : ℤ → A)) := by
  apply (p_unit_alg p _).mul_right_inj.mp
  rw [delta_spec, mul_sub, mul_add, delta_spec, delta_spec,
    ← map_pow, add_pow_prime_eq' p.property]
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring

lemma delta_mul (x y : ℤ → A) :
    delta p (x * y) = delta p x * y + shift (-1) x ^ p.val * delta p y := by
  apply (p_unit_alg p _).mul_right_inj.mp
  rw [delta_spec, mul_add, ← mul_assoc, delta_spec,
    mul_left_comm (p.val : ℤ → A) _ (delta p y), delta_spec, map_mul, mul_pow]
  ring

/-- compatible to depth n -/
@[expose] def Valid (n : ℕ) (x : ℤ → A) : Prop :=
  ∀ i, i < n → ∀ j, ‖(delta p)^[i] x j‖ ≤ 1

lemma Valid.shift (i : ℤ) {n : ℕ} {x : ℤ → A} (h : Valid p n x) :
    Valid p n (shift i x) := by
  have comm : Function.Commute (delta p) (W.shift (A := A) i) := delta_shift p i
  intro k hk j
  rw [comm.iterate_left k]
  exact h k hk (j + i)

lemma valid_succ {n : ℕ} {x : ℤ → A} :
    Valid p (n + 1) x ↔ (∀ j, ‖x j‖ ≤ 1) ∧ Valid p n (delta p x) := by
  constructor
  · exact fun h => ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h,g⟩ (_|i) hi
    · exact h
    · exact g i (Nat.lt_of_succ_lt_succ hi)

/-- The backward difference at the next index uses the current window entry. -/
lemma step_window (j : ℤ) (x : ℤ → A) :
    step p (window j x) = window (j + 1) (delta p x) := by
  funext n
  simp only [step_apply, window]
  rw [show j + n = j + 1 + n + -1 by omega,
    show j + (↑(n + 1) : ℤ) = j + 1 + n by omega]
  rfl

/-- Each unilateral step advances the start of the differentiated window by one. -/
lemma iter_window (j : ℤ) (x : ℤ → A) (i : ℕ) :
    (step p)^[i] (window j x) = window (j + i) ((delta p)^[i] x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, step_window, Function.iterate_succ_apply',
      Nat.cast_succ, add_assoc]

/-- At height zero the windows test every coordinate of every required iterate.
No Witt lift or completeness assumption is needed. -/
lemma valid_iff_windows {k : ℕ} {x : ℤ → A} :
    Valid p k x ↔ ∀ j : ℤ, Prec p Height k 0 (window j x) := by
  simp only [prec_steps, iter_window]
  simp only [window, Height, mul_zero, neg_zero, Real.exp_zero, Nat.cast_zero, add_zero]
  constructor
  · intro hx j i hi
    exact hx i hi (j + i)
  · intro hw i hi j
    simpa only [sub_add_cancel] using hw (j - i) i hi

end OAI.NumberTheory.RankCircuits.W
