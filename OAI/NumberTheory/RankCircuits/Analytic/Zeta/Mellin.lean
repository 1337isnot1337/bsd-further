/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Charge
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Mellin integral computation, exploiting pure gamma type for Galois fields. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real Set MeasureTheory NumberField Module

variable (K : Type*) [Field K] [NumberField K]

open Classical in
/-- Gamma step: 2 for totally real, 1 for totally complex. -/
def k : ℕ := if ∃ w : InfinitePlace K, w.IsReal then 2 else 1

def d : ℝ := finrank ℚ K
def copies := Fintype.card (InfinitePlace K)
def C : ℝ := d K / 2 * (rdLog K - log (2*π / k K))

lemma d_pos : 0 < d K := deg_cast_pos K

lemma k_cases : k K = 1 ∨ k K = 2 := by unfold k; split <;> simp

lemma k_pos : 0 < (k K : ℝ) := by cash [k_cases K]

lemma k_rat : k ℚ = 2 := ite_eq_left ⟨default, IsTotallyReal.isReal _⟩

lemma k_complex [IsTotallyComplex K] : k K = 1 := by
  refine ite_eq_right ?_
  rintro ⟨w, hw⟩
  exact InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w) hw

variable [IsGalois ℚ K]

lemma mult_k (w : InfinitePlace K) : w.mult * k K = 2 := by
  -- All infinite places lie over the unique infinite place of ℚ.
  have real : (∃ v : InfinitePlace K, v.IsReal) ↔ w.IsReal := by
    refine ⟨?_, fun hw ↦ ⟨w, hw⟩⟩
    rintro ⟨v, hv⟩
    obtain ⟨σ, rfl⟩ := InfinitePlace.exists_smul_eq_of_comap_eq
      (k := ℚ) (w := v) (w' := w) (Subsingleton.elim ..)
    exact InfinitePlace.isReal_smul_iff.mpr hv
  by_cases hw : w.IsReal
  · rw [hw.mult_eq_one, k, ite_eq_left (real.mpr hw), one_mul]
  · rw [k, ite_eq_right (mt real.mp hw), mul_one]
    exact (InfinitePlace.not_isReal_iff_isComplex.mp hw).mult_eq_two

lemma copies_eq : (copies K : ℝ) = d K * k K / 2 := by
  rw [eq_div_iff (by norm_num)]
  unfold d copies
  norm_cast
  rw [← InfinitePlace.sum_mult_eq, Finset.sum_mul]
  simp [mult_k]

lemma mult_val (w : InfinitePlace K) : (w.mult : ℝ) = 2 / k K := by
  rw [eq_div_iff (k_pos K).ne']
  exact_mod_cast mult_k K w

lemma log_integral {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x : ℝ, exp (2*a*x - r*(exp x)^2)) = exp (-a * log r) * Gamma a / 2 := by
  -- With t = exp x the Jacobian accounts for one power of t.
  calc
    _ = ∫ t : ℝ in Ioi 0, t ^ (2 * a - 1) * exp (-r * t ^ (2 : ℝ)) := by
      rw [← integral_comp_exp]
      congr 1
      funext x
      rw [smul_eq_mul, Real.rpow_two, Real.rpow_def_of_pos (exp_pos _), log_exp,
        ← exp_add, ← exp_add]
      congr 1
      ring
    _ = _ := by
      rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by linarith) hr,
        sub_add_cancel, neg_div, mul_div_cancel_left₀ _ (by norm_num), Real.rpow_def_of_pos hr,
        mul_comm (log r)]
      ring

def infFactor (s : ℝ) :=
  exp (C K * s) * (Gamma (s / k K) / 2)^copies K

omit [IsGalois ℚ K] in
lemma infFactor_pos {s : ℝ} (hs : 0 < s) : 0 < infFactor K s := by
  have := Gamma_pos_of_pos (div_pos hs (k_pos K))
  unfold infFactor; positivity

omit [IsGalois ℚ K] in
/-- For positive s and common place multiplicity 2 / k, each infinite place
contributes the same gamma integral. -/
lemma arch_mellin (hm : ∀ w : InfinitePlace K, (w.mult : ℝ) = 2 / k K)
    {s : ℝ} (hs : 0 < s) :
    (∫ y : Y K, exp (s * sumArch y) * Point.weight y) =
      (exp (-(s / k K) * log (2 * π / k K)) * Gamma (s / k K) / 2) ^ copies K := by
  let a := s / k K
  let r := 2 * π / k K
  have ha : 0 < a := div_pos hs (k_pos K)
  have hr : 0 < r := div_pos (by positivity) (k_pos K)
  have factor (y : Y K) : exp (s * sumArch y) * Point.weight y =
      ∏ w, exp (2 * a * y w - r * (exp (y w)) ^ 2) := by
    rw [Point.weight, ← exp_add, ← exp_sum, sumArch, sumArch,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hm]
    unfold a r
    ring
  simp_rw [factor]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun (_ : InfinitePlace K) x ↦ exp (2 * a * x - r * (exp x) ^ 2)),
    Finset.prod_const, Finset.card_univ, log_integral ha hr, copies]

lemma cell_mellin (J : FI K) {s : ℝ} (hs : 0 < s) :
    (∫ y : Y K, exp (s * deg J y) * Point.weight y) =
      infFactor K s * exp (s * mass J) := by
  -- The ideal contributes only a constant to the degree.
  simp_rw [deg, mul_add s (offset K + mass J), exp_add, mul_assoc]
  rw [integral_const_mul, arch_mellin K (mult_val K) hs, mul_div_assoc, mul_pow,
    ← exp_nat_mul, ← mul_assoc, ← exp_add, infFactor, mul_right_comm (exp (C K * s)),
    ← exp_add]
  congr 2
  rw [copies_eq]
  unfold C offset d
  have := k_pos K
  field_simp
  ring

open Classical in
lemma cell_charge (J : FI K) {s : ℝ} (hs : 0 < s) :
    (∫⁻ y : Y K, ep (s * Point.b ⟨J,y⟩) * Point.W ⟨J,y⟩) =
      if 1 ≤ J then ENNReal.ofReal (infFactor K s) * ep (s * mass J) else 0 := by
  simp only [Point.W]
  split
  · have hi : Integrable (fun y ↦ exp (s * deg J y) * Point.weight y) := by
      apply Integrable.of_integral_ne_zero
      rw [cell_mellin K J hs]
      exact (mul_pos (infFactor_pos K hs) (exp_pos _)).ne'
    rw [ep, ← ENNReal.ofReal_mul (infFactor_pos K hs).le, ← cell_mellin K J hs,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (exp_pos _).le (exp_pos _).le)]
    simp_rw [ENNReal.ofReal_mul (exp_pos _).le]
    rfl
  · simp

end OAI.NumberTheory.RankCircuits.Zeta
