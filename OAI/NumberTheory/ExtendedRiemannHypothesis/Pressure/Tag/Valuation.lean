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
  obtain ⟨a, b, hab⟩ := (hp.coprime_iff_not_dvd.mpr hn).isCoprime
  have h : (a : K) * p + (b : K) * n = 1 := by
    simpa using congrArg (fun z : ℤ => (z : K)) hab
  have hmul (z : ℤ) (x : K) : v (z * x) ≤ v x := by
    rw [map_mul]
    exact mul_le_of_le_one_left (v.nonneg x)
      (hv.apply_intCast_le_one (by simp) (map_one v) v.map_neg)
  have hmax : 1 ≤ max (v p) (v n) := calc
    1 = v ((a : K) * p + (b : K) * n) := by rw [h, map_one]
    _ ≤ max (v ((a : K) * p)) (v ((b : K) * n)) := hv _ _
    _ ≤ max (v p) (v n) := max_le_max (hmul a p) (hmul b n)
  exact (le_max_iff.mp hmax).resolve_left hv'.not_ge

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

lemma defect_div (j : ℕ) :
    defect p j = defect p (j / p) + ((j % p : ℕ) : ℝ) / ((p : ℝ) - 1) := by
  rw [defect_eq_digit_sum, defect_eq_digit_sum]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  rw [Nat.digits_def' hp.out.one_lt hj, List.sum_cons, Nat.cast_add, add_div, add_comm]

/-- Sub-linearity; no explicit logarithmic estimate needed. -/
lemma defect_le (ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    defect p j ≤ ε * j + 2 / ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases le_or_gt (j : ℝ) (2 / ε) with hj | hj
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hε.le (Nat.cast_nonneg _)))
      exact ((sub_le_self _ (Nat.cast_nonneg _)).trans
        (div_le_self (Nat.cast_nonneg _) (by linarith))).trans hj
    have hj0 : 0 < j := by exact_mod_cast lt_trans (by positivity : 0 < 2 / ε) hj
    have hm : ((j % p : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast Nat.mod_lt j hp.out.pos
    have hdiv : 2 * ((j / p : ℕ) : ℝ) ≤ j := by
      refine (mul_le_mul_of_nonneg_right hp2 (Nat.cast_nonneg _)).trans ?_
      exact_mod_cast Nat.mul_div_le j p
    rw [defect_div]
    calc
      _ ≤ (ε * ((j / p : ℕ) : ℝ) + 2 / ε) + 1 :=
        add_le_add (ih _ (Nat.div_lt_self hj0 hp.out.one_lt))
          ((div_le_one (by linarith)).mpr (by linarith))
      _ ≤ _ := by
        have hk := mul_le_mul_of_nonneg_left hdiv hε.le
        linarith only [hk, (div_lt_iff₀ hε).mp hj]

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
