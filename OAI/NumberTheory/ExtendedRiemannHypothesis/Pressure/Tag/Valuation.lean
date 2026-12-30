/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Legendre estimates for local comparison
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

variable {p : ℕ}

section
variable {K : Type*} [Field K]

/-! ## Restriction of a hot absolute value -/

lemma av_natCast_of_not_dvd (hp : p.Prime) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hv' : v p < 1) {n : ℕ} (hn : ¬p ∣ n) : v n = 1 := by
  refine le_antisymm (hv.apply_natCast_le_one (by simp) (map_one v)) ?_
  -- Bézout's identity gives 1 ≤ max (v p) (v n) since integer coefficients have value ≤ 1.
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  have bezout : (a : K) * p + (b : K) * n = 1 := by
    simpa using congrArg (Int.cast : ℤ → K) hab
  have bound (z : ℤ) (x : K) : v ((z : K) * x) ≤ v x := by
    rw [map_mul]
    exact mul_le_of_le_one_left (v.nonneg x)
      (hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg)
  have h := (hv _ _).trans (max_le_max (bound a p) (bound b n))
  rw [bezout, map_one] at h
  exact (le_max_iff.mp h).resolve_left hv'.not_ge

variable [hp : Fact p.Prime]

lemma av_natCast {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (hv' : v p < 1)
    {n : ℕ} (hn : n ≠ 0) : v n = v p ^ padicValNat p n := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, map_mul, av_natCast_of_not_dvd hp.out hv hv'
    (Nat.not_dvd_ordCompl hp.out hn), mul_one, Nat.cast_pow, map_pow,
    Nat.factorization_def _ hp.out]

end

variable [hp : Fact p.Prime]

/-! ## Legendre defect -/

/-- The digit sum divided by `p-1`, in charge units. -/
def defect (p j : ℕ) : ℝ := (j : ℝ) / ((p : ℝ) - 1) - padicValNat p j.factorial

private lemma base_sub_one_pos : 0 < (p : ℝ) - 1 :=
  sub_pos.mpr (by exact_mod_cast hp.out.one_lt)

private lemma defect_mul_eq_digit_sum (j : ℕ) :
    defect p j * (p - 1) = ((p.digits j).sum : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (sub_one_mul_padicValNat_factorial (p := p) j)
  rw [Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one,
    Nat.cast_sub (Nat.digit_sum_le p j)] at h
  rw [defect, sub_mul, div_mul_cancel₀ _ base_sub_one_pos.ne', mul_comm, h, sub_sub_cancel]

lemma defect_nonneg (j : ℕ) : 0 ≤ defect p j := by
  apply (mul_nonneg_iff_of_pos_right (base_sub_one_pos (p := p))).mp
  rw [defect_mul_eq_digit_sum]
  exact Nat.cast_nonneg _

/-- The square of the digit sum grows at most linearly.
The factor two in the sum-of-squares bound is absorbed by the base. -/
private lemma digit_sum_sq_le (j : ℕ) :
    (p.digits j).sum ^ 2 ≤ 2 * j * (p - 1) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain rfl | hj := j.eq_zero_or_pos
    · simp
    have digit : (j % p) ^ 2 ≤ j % p * (p - 1) := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.le_pred_of_lt (Nat.mod_lt j hp.out.pos))
    have rest : (p.digits (j / p)).sum ^ 2 ≤ p * (j / p) * (p - 1) := by
      apply (ih _ (Nat.div_lt_self hj hp.out.one_lt)).trans
      gcongr
      exact hp.out.two_le
    rw [Nat.digits_of_two_le_of_pos hp.out.two_le hj, List.sum_cons]
    calc
      _ ≤ 2 * ((j % p) ^ 2 + (p.digits (j / p)).sum ^ 2) := add_sq_le ..
      _ ≤ 2 * (j % p * (p - 1) + p * (j / p) * (p - 1)) :=
        Nat.mul_le_mul_left 2 (Nat.add_le_add digit rest)
      _ = _ := by rw [← add_mul, Nat.mod_add_div, mul_assoc]

lemma defect_sq (j : ℕ) : defect p j ^ 2 * (p - 1) ≤ 2 * j := by
  apply (mul_le_mul_iff_left₀ (base_sub_one_pos (p := p))).mp
  rw [mul_assoc, ← sq, ← mul_pow, defect_mul_eq_digit_sum]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_sub hp.out.one_lt.le] using (Nat.cast_le (α := ℝ)).mpr (digit_sum_sq_le (p := p) j)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
