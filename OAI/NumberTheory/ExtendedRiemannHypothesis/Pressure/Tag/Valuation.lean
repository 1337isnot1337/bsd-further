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
  -- Choose a multiple of n of the form q * p + 1. Its absolute value is one.
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.coprime_iff_not_dvd.mpr hn).symm hp.one_lt
  have hsmall (q : ℕ) : v ((q : K) * p) < v 1 := by
    rw [map_one]
    exact (hv.nmul_le (map_zero_le v _)).trans_lt hv'
  calc
    1 = v ((n * m : ℕ) : K) := by
      rw [← Nat.div_add_mod' (n * m) p, hm, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        hv.add_eq_right_of_lt v.map_neg (hsmall _), map_one]
    _ ≤ v n := by
      rw [Nat.mul_comm, Nat.cast_mul]
      exact hv.nmul_le (map_zero_le v _)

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

private lemma defect_eq_digit_sum (j : ℕ) :
    defect p j = ((p.digits j).sum : ℝ) / (p - 1) := by
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have h := congrArg (Nat.cast : ℕ → ℝ) (sub_one_mul_padicValNat_factorial (p := p) j)
  rw [Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one,
    Nat.cast_sub (Nat.digit_sum_le p j)] at h
  rw [defect, div_sub' (sub_pos.mpr hp1).ne', h, sub_sub_cancel]

lemma defect_nonneg (j : ℕ) : 0 ≤ defect p j := by
  rw [defect_eq_digit_sum]
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hp.out.one_lt.le))

/-- The square of the digit sum grows at most linearly.
The factor two in the sum-of-squares bound is absorbed by the base. -/
private lemma digit_sum_sq_le (digits : List ℕ) (hd : ∀ d ∈ digits, d < p) :
    digits.sum ^ 2 ≤ 2 * Nat.ofDigits p digits * (p - 1) := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hd, hds⟩ := List.forall_mem_cons.mp hd
    rw [List.sum_cons, Nat.ofDigits_cons, mul_assoc, add_mul]
    refine (add_sq_le ..).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add ?_ ?_))
    · rw [sq]
      exact Nat.mul_le_mul_left d (Nat.le_pred_of_lt hd)
    · apply (ih hds).trans
      gcongr
      exact hp.out.two_le

lemma defect_sq (j : ℕ) : defect p j ^ 2 * (p - 1) ≤ 2 * j := by
  have bound := digit_sum_sq_le (p := p) (p.digits j) fun _ => Nat.digits_lt_base hp.out.one_lt
  rw [Nat.ofDigits_digits] at bound
  have h : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.out.one_lt)
  rw [defect_eq_digit_sum, div_pow, sq ((p : ℝ) - 1), ← div_div,
    div_mul_cancel₀ _ h.ne', div_le_iff₀ h]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_sub hp.out.one_lt.le] using (Nat.cast_le (α := ℝ)).mpr bound

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
