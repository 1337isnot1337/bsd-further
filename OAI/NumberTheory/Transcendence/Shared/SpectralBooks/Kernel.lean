/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Wick
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.LinearCombination

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/WickKernel

/-! # Integral expansions of the fermionic contraction kernel

After setting `z = 1` and `w = X`, the creation-deletion contraction
is the expansion of a power of `(1-X)⁻¹`. Forward and reversed products
expand at zero and infinity respectively. We clear the poles in each
chart, then compare the remaining Laurent coefficients.
-/

noncomputable section
namespace Fermion
open PowerSeries
open scoped PowerSeries

/-- Numerator from differentiating the two ends of the propagator. -/
def kernelNumerator (i j : ℕ) : ℤ := (-1) ^ i * ((i + j).choose i : ℤ)

/-- The forward expansion of `(1-X)^(-k)`, extended by zero at negative degrees. -/
def forwardKernel (k : ℕ) : ℤ → ℤ
  | .ofNat n => coeff n (invOneSubPow ℤ k).val
  | .negSucc _ => 0

theorem forwardKernel_succ_nat (k n : ℕ) : forwardKernel (k + 1) n = ((k + n).choose k : ℤ) := by
  simp [forwardKernel, invOneSubPow_val_succ_eq_mk_add_choose]

/--
The differentiated scalar from contracting a mode `r` of the first
field with the matching mode of the second field.
-/
theorem differentiated_kernel (r i j : ℕ)
    : negativeChoose r i * (r.choose j : ℤ)
      = kernelNumerator i j * forwardKernel (i + j + 1) ((r : ℤ) - j) := by
  by_cases h : j ≤ r
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add, add_sub_cancel_left, forwardKernel_succ_nat]
    have hn := Nat.choose_mul (n := i + j + t) (k := i + j) (s := i) (by omega)
    have hsub : i + j + t - i = j + t := by omega
    rw [hsub, Nat.add_sub_cancel_left] at hn
    have hn'
        : ((j + t + i).choose i : ℤ) * (j + t).choose j
          = ((i + j).choose i : ℤ) * (i + j + t).choose (i + j) := by
      exact_mod_cast (by simpa [add_assoc, add_comm, add_left_comm, mul_comm] using hn.symm
        : (j + t + i).choose i * (j + t).choose j = (i + j).choose i * (i + j + t).choose (i + j))
    simpa only [negativeChoose, kernelNumerator, mul_assoc] using congrArg ((-1 : ℤ) ^ i * ·) hn'
  · rw [Nat.choose_eq_zero_of_lt (by omega : r < j)]
    have he : (r : ℤ) - j = .negSucc (j - r - 1) := by omega
    simp [he, forwardKernel]

end Fermion
end
end

noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial

/-!
## The two charts of a pole

Work with polynomial approximants in the local variable, which is X at zero
and X⁻¹ at infinity. In the latter chart the factor (-X⁻¹)^k converts
(1-X⁻¹)^(-k) into (1-X)^(-k). Clearing poles works *before* extracting
any Laurent coefficient. It leaves just a constant or one geometric series.
-/

def poleEmbed (rev : Bool) (k : ℕ) (P : Polynomial ℤ) : LaurentPolynomial ℤ :=
  if rev then
    LaurentPolynomial.C ((-1) ^ k) * (T (-(k : ℤ)) * invert P.toLaurent)
  else
    P.toLaurent

private theorem poleEmbed_mul (rev : Bool) (k l : ℕ) (P Q : Polynomial ℤ)
    : poleEmbed rev (k + l) (P * Q) = poleEmbed rev k P * poleEmbed rev l Q := by
  cases rev
  · simp [poleEmbed]
  · simp only [poleEmbed, ite_true, pow_add, map_mul, Nat.cast_add, neg_add, T_add]
    ring

/--
Coefficientwise approximation of the order-`k` pole with numerator `c`.
The polynomial witnesses use the ordinary variable even in the reverse chart.
-/
def PoleApprox (rev : Bool) (k : ℕ) (c : ℤ) (p : ℕ → LaurentPolynomial ℤ) : Prop :=
  ∃ P : ℕ → Polynomial ℤ,
    (∀ N, p N = poleEmbed rev k (P N))
      ∧ ∀ n : ℕ, ∀ᶠ N in atTop, (P N).coeff n = c * forwardKernel k n

namespace PoleApprox

theorem constant (rev : Bool) (c : ℤ) : PoleApprox rev 0 c (fun _ ↦ LaurentPolynomial.C c) := by
  refine ⟨fun _ ↦ Polynomial.C c, fun N ↦ ?_, fun n ↦ Eventually.of_forall fun N ↦ ?_⟩
  · cases rev <;> simp [poleEmbed]
  · change (Polynomial.C c).coeff n = c * PowerSeries.coeff n _
    rw [Polynomial.coeff_C, invOneSubPow_zero]
    simp [mul_ite]

theorem mul
    {rev : Bool} {k l : ℕ} {c d : ℤ} {p q : ℕ → LaurentPolynomial ℤ}
    (hp : PoleApprox rev k c p) (hq : PoleApprox rev l d q)
    : PoleApprox rev (k + l) (c * d) (fun N ↦ p N * q N) := by
  obtain ⟨P, hP, cp⟩ := hp
  obtain ⟨Q, hQ, cq⟩ := hq
  refine ⟨fun N ↦ P N * Q N, fun N ↦ by dsimp only; rw [hP, hQ, poleEmbed_mul], fun n ↦ ?_⟩
  filter_upwards [(eventually_all_finset (Finset.antidiagonal n)).mpr
      (fun (t : ℕ × ℕ) _ ↦ (cp t.1).and (cq t.2))] with N hN
  rw [Polynomial.coeff_mul]
  change _ = (c * d) * coeff n (invOneSubPow ℤ (k + l)).val
  rw [invOneSubPow_add, Units.val_mul, PowerSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [(hN t ht).1, (hN t ht).2]
  unfold forwardKernel
  ring

end PoleApprox

/-- The clearing factor works in both charts since (1-X) * (-X⁻¹) = 1-X⁻¹. -/
theorem PoleApprox.clear {rev : Bool} {k L : ℕ} {c : ℤ} {p : ℕ → LaurentPolynomial ℤ}
    (h : PoleApprox rev (k + L) c p) :
    PoleApprox rev k c (fun N ↦ (1 - T 1) ^ L * p N) := by
  obtain ⟨P, hp, cp⟩ := h
  let D : Polynomial ℤ := (1 - Polynomial.X) ^ L
  refine ⟨fun N ↦ D * P N, fun N ↦ ?_, fun n ↦ ?_⟩
  · dsimp only
    rw [hp]
    cases rev
    · simp [D, poleEmbed]
    have hT : (1 - T 1) * (-(T (-1) : LaurentPolynomial ℤ)) = 1 - T (-1) := by
      rw [mul_neg, sub_mul, one_mul, ← T_add]
      simp [sub_eq_add_neg, add_comm]
    simp only [poleEmbed, ite_true, D, map_pow, map_neg, map_one, map_sub,
      Polynomial.toLaurent_X, invert_T, pow_add, map_mul, Nat.cast_add, neg_add, T_add]
    rw [← hT, mul_pow, neg_pow (T (-1) : LaurentPolynomial ℤ), T_pow, mul_neg_one]
    ring
  · filter_upwards [(eventually_all_finset (Finset.antidiagonal n)).mpr
      (fun t _ ↦ cp t.2)] with N hN
    change _ = c * coeff n (invOneSubPow ℤ k).val
    rw [Polynomial.coeff_mul,
      ← one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℤ k L,
      PowerSeries.coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have e : D.coeff t.1 = coeff t.1 ((1 - X : PowerSeries ℤ) ^ L) := by
      rw [← Polynomial.coeff_coe]
      simp [D]
    rw [hN t ht, e]
    unfold forwardKernel
    ring

private theorem coeff_toLaurent_nat (P : Polynomial ℤ) (n : ℕ)
    : P.toLaurent.coeff n = P.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n

private theorem coeff_toLaurent_neg (P : Polynomial ℤ) (n : ℕ)
    : P.toLaurent.coeff (.negSucc n) = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_not_mem_image_support
  rintro ⟨a, _, ha⟩
  change (a : ℤ) = .negSucc n at ha
  omega

theorem PoleApprox.coeff
    {rev : Bool} {k : ℕ} {c : ℤ} {p : ℕ → LaurentPolynomial ℤ} (h : PoleApprox rev k c p) (s : ℤ)
    : ∀ᶠ N in atTop, (p N).coeff s =
        c * (if rev then (-1) ^ k * forwardKernel k (-s - k) else forwardKernel k s) := by
  obtain ⟨P, hP, cp⟩ := h
  have hcoeff (t : ℤ) : ∀ᶠ N in atTop, (P N).toLaurent.coeff t = c * forwardKernel k t := by
    cases t with
    | ofNat n => simpa only [Int.ofNat_eq_natCast, coeff_toLaurent_nat] using cp n
    | negSucc n =>
      exact Eventually.of_forall fun N ↦ by rw [coeff_toLaurent_neg]; simp [forwardKernel]
  cases rev
  · simpa [hP, poleEmbed] using hcoeff s
  · filter_upwards [hcoeff (-s-k)] with N hN
    rw [hP]
    simp only [poleEmbed, ite_true]
    change (AddMonoidAlgebra.single 0 ((-1 : ℤ) ^ k)
        * (AddMonoidAlgebra.single (-(k : ℤ)) 1 * invert (P N).toLaurent)).coeff s
      = _
    simp only [AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add, neg_neg, one_mul,
      invert_apply]
    rw [show -((k : ℤ) + s) = -s - k by ring, hN]
    ring

/-- After clearing all poles the two expansions agree coefficientwise. -/
theorem PoleApprox.agree {k : ℕ} {c : ℤ} {p q : ℕ → LaurentPolynomial ℤ}
    (hp : PoleApprox false k c p) (hq : PoleApprox true k c q) (s : ℤ) :
    ∀ᶠ N in atTop, ((1 - T 1) ^ k * p N).coeff s = ((1 - T 1) ^ k * q N).coeff s := by
  rw [← zero_add k] at hp hq
  filter_upwards [hp.clear.coeff s, hq.clear.coeff s] with N hf hg
  rw [hf, hg]
  have eq (z : ℤ) : forwardKernel 0 z = if z = 0 then 1 else 0 := by
    cases z <;> simp [forwardKernel, invOneSubPow_zero]
  simp [eq]

/-- A single remaining pole gives complementary half-lines with opposite signs. -/
theorem PoleApprox.jump {L : ℕ} {c : ℤ} {p q : ℕ → LaurentPolynomial ℤ}
    (hp : PoleApprox false (L + 1) c p) (hq : PoleApprox true (L + 1) c q) (s : ℤ) :
    ∀ᶠ N in atTop, ((1 - T 1) ^ L * p N).coeff s - ((1 - T 1) ^ L * q N).coeff s = c := by
  rw [add_comm L] at hp hq
  filter_upwards [hp.clear.coeff s, hq.clear.coeff s] with N hf hg
  rw [hf, hg, ← mul_sub]
  rcases s with n | n
  · rw [show - Int.ofNat n - (↑(1 : ℕ) : ℤ) = Int.negSucc n by
      simp [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega]
    simp [forwardKernel, invOneSubPow]
  · rw [show - Int.negSucc n - (↑(1 : ℕ) : ℤ) = Int.ofNat n by
      simp [Int.ofNat_eq_natCast, Int.negSucc_eq]]
    simp [forwardKernel, invOneSubPow]

end Fermion

end

section -- Fermion/WickContractionApprox

/-! # Pole approximation for a single contraction -/

noncomputable section
namespace Fermion
open LaurentPolynomial Finset Filter

private theorem reverse_kernelNumerator (i j : ℕ)
    : - kernelNumerator j i = (-1) ^ (i + j + 1) * kernelNumerator i j := by
  have hsign : (-1 : ℤ) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  unfold kernelNumerator
  rw [add_comm j i, ← Nat.choose_symm_add (a := i) (b := j), pow_succ, pow_add]
  linear_combination ((-1 : ℤ)^j * ((i+j).choose i : ℤ)) * hsign

/--
Interchange the variables by inverting the Laurent variable and shifting
the degree. The shift is independent of the mode.
-/
private theorem reverse_contraction (N i j : ℕ)
    : contractionPolynomial N (true, j) (false, i)
      = T (-(i + j + 1 : ℤ)) * invert (contractionPolynomial N (false, j) (true, i)) := by
  rw [contractionPolynomial, contractionPolynomial, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [creationCoeff, annihilationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
    ite_true, T_zero, mul_one, map_mul, invert_C, invert_T]
  rw [mul_right_comm (C _) (T _) (C _), ← mul_assoc (C _) (C _), mul_left_comm (T _), ← T_add]
  congr 2
  ring

private theorem forward_approx (i j : ℕ)
    : PoleApprox false (i + j + 1) (kernelNumerator i j)
      (fun N ↦ contractionPolynomial N (false, i) (true, j)) := by
  refine ⟨
    fun N ↦
      ∑ t ∈ range (N-j), Polynomial.monomial t
        (kernelNumerator i j * forwardKernel (i+j+1) t),
    fun N ↦ ?_,
    fun n ↦ ?_
  ⟩
  · simp only [contractionPolynomial, poleEmbed, Bool.false_eq_true, ite_false, map_sum,
      Polynomial.toLaurent_C_mul_T]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦
      annihilationCoeff (false, i) r * creationCoeff (true, j) r)]
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      by_cases hj : j ≤ N
      · rw [show N + 1 - j = (N - j) + 1 by omega, sum_range_succ]
        congr 1
        simp only [annihilationCoeff, creationCoeff, fieldExponent, Bool.false_eq_true, ite_false,
          ite_true, T_zero, mul_one, Nat.cast_sub hj, ← mul_assoc, ← map_mul, differentiated_kernel]
      · simp [show N + 1 - j = 0 by omega, show N - j = 0 by omega, creationCoeff,
          Nat.choose_eq_zero_of_lt (by omega : N < j)]
  · filter_upwards [eventually_ge_atTop (n+j+1)] with N hN
    simp [Polynomial.coeff_monomial, show n < N - j by omega]

/-- Both orientations approximate the same differentiated propagator. -/
theorem poleApprox_contractionPolynomial (rev : Bool) (i j : ℕ)
    : PoleApprox rev (i + j + 1) (kernelNumerator i j) (fun N ↦
      if rev then
        - contractionPolynomial N (true, j) (false, i)
      else
        contractionPolynomial N (false, i) (true, j)) := by
  cases rev
  · exact forward_approx i j
  obtain ⟨P, hP, cp⟩ := forward_approx j i
  rw [add_comm j i] at hP cp
  let d : ℤ := (-1) ^ (i + j + 1)
  have hd : d * d = 1 := by unfold d; rw [← mul_pow]; simp
  refine ⟨fun N ↦ Polynomial.C (-d) * P N, fun N ↦ ?_, fun n ↦ ?_⟩
  · simp only [ite_true, reverse_contraction, hP, poleEmbed, Bool.false_eq_true, ite_false,
      Nat.cast_add, Nat.cast_one, map_mul, Polynomial.toLaurent_C, invert_C, map_neg]
    have hm : C d * C d = 1 := by rw [← map_mul, hd, map_one]
    change _ = C d * _
    linear_combination T (-(i+j+1 : ℤ)) * invert (P N).toLaurent * hm
  · filter_upwards [cp n] with N hn
    rw [Polynomial.coeff_C_mul, hn, ← mul_assoc, neg_mul, ← mul_neg, reverse_kernelNumerator,
      ← mul_assoc, hd, one_mul]

end Fermion

end

end

section -- Fermion/WickPoles

/-! # Pole orders of partial Wick contractions

A matched pair of derivative orders `i,j` contributes `i+j+1` poles.
Each unmatched field has strictly positive doubled energy, so a partial
matching of equal-size lists loses at least one pole.
-/

namespace Fermion

variable {α : Type*}

/-- Doubled energy of a list of possibly labeled differentiated fields. -/
def wordWeight (mode : α → ℕ) (l : List α) : ℕ := (l.map (fun x ↦ 2 * mode x + 1)).sum

theorem wordWeight_eq (mode : α → ℕ) (l : List α)
    : wordWeight mode l = 2 * (l.map mode).sum + l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [wordWeight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private theorem wordWeight_erase (mode : α → ℕ) (l : List α) (j : Fin l.length)
    : wordWeight mode (l.eraseIdx j.val) + (2 * mode l[j.val] + 1) = wordWeight mode l := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons x l ih =>
    cases j using Fin.cases with
    | zero => simp [wordWeight, Nat.add_comm]
    | succ k =>
      have h := ih k
      simp only [wordWeight, List.map_cons, List.sum_cons, Fin.val_succ, List.eraseIdx_cons_succ,
          List.getElem_cons_succ]
        at *
      omega

open Filter LaurentPolynomial

/-- Each contraction contributes exactly half the energy of its two fields
to the pole order. Keep the energy balance in the induction so both charts
share one order and one signed numerator without counting pairs separately. -/
theorem Matching.pole_balance (l r : List FieldLabel) (p : Matching l r)
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true) :
    ∃ k : ℕ, 2 * k + wordWeight Prod.snd p.residual =
      wordWeight Prod.snd l + wordWeight Prod.snd r ∧
      ∀ rev : Bool, PoleApprox rev k (p.weight (fun x y ↦ kernelNumerator x.2 y.2))
        (fun N ↦ p.weight (fun x y ↦
          if rev then -contractionPolynomial N y x else contractionPolynomial N x y)) := by
  induction l generalizing r with
  | nil =>
    refine ⟨0, by simp [wordWeight, residual], fun rev ↦ ?_⟩
    simpa [weight] using PoleApprox.constant rev 1
  | cons x l ih =>
    have hl' : ∀ f ∈ l, f.1 = false := fun f hf ↦ hl f (List.mem_cons_of_mem _ hf)
    rcases p with p | ⟨j, p⟩
    · obtain ⟨k, hk, h⟩ := ih r p hl' hr
      refine ⟨k, ?_, h⟩
      simp only [residual, wordWeight, List.map_cons, List.sum_cons] at *
      omega
    · obtain ⟨k, hk, h⟩ := ih _ p hl' (fun y hy ↦ hr _ (List.mem_of_mem_eraseIdx hy))
      refine ⟨x.2 + r[j.val].2 + 1 + k, ?_, fun rev ↦ ?_⟩
      · have he := wordWeight_erase Prod.snd r j
        simp only [residual, wordWeight, List.map_cons, List.sum_cons] at *
        omega
      · have hpair := poleApprox_contractionPolynomial rev x.2 r[j.val].2
        rw [← hl x List.mem_cons_self, ← hr _ (List.getElem_mem j.isLt),
          Prod.mk.eta, Prod.mk.eta, hr _ (List.getElem_mem j.isLt)] at hpair
        have hsign := PoleApprox.constant rev (((-1 : ℤ) ^ l.length) * (-1) ^ j.val)
        simpa only [weight, Nat.zero_add, map_mul, map_pow, map_neg, map_one, mul_assoc]
          using (hsign.mul hpair).mul (h rev)

/-- A full matching leaves one pole. Every other matching has all its
poles cleared, even after convolution with its fixed Laurent residual. -/
theorem Matching.eventually_clear_term
    {l r : List FieldLabel} (p : Matching l r) (hlen : l.length = r.length) (hne : l ≠ [])
    (hl : ∀ f ∈ l, f.1 = false) (hr : ∀ g ∈ r, g.1 = true)
    (α β : State) (s : ℤ)
    : let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
      let P := mixedNormal p.residual α β
      ∀ᶠ N in atTop, ((1 - T 1) ^ L * (p.weight (contractionPolynomial N) * P)).coeff s -
        ((1 - T 1) ^ L * (p.weight (fun x y => -contractionPolynomial N y x) * P)).coeff s =
        if p.residual = [] then p.weight (fun x y => kernelNumerator x.2 y.2) *
          (if α = β then 1 else 0) else 0 := by
  obtain ⟨k, balance, both⟩ := p.pole_balance l r hl hr
  have hf := both false
  have hg := both true
  rw [wordWeight_eq, wordWeight_eq Prod.snd l, wordWeight_eq Prod.snd r] at balance
  let L := order (wordWeight Prod.snd l) (wordWeight Prod.snd r)
  by_cases hp : p.residual = []
  · have full : k = L + 1 := by
      have := List.length_pos_iff.mpr hne
      simp only [hp, List.map_nil, List.sum_nil, List.length_nil] at balance
      simp only [L, order, wordWeight_eq]
      omega
    rw [full] at hf hg
    by_cases h : α = β
    · simpa [hp, mixedNormal, h] using hf.jump hg s
    · simp [hp, mixedNormal, h]
  · let P := (1 - T 1) ^ (L - k) * mixedNormal p.residual α β
    have he (f : LaurentPolynomial ℤ) :
        (1 - T 1) ^ L * (f * mixedNormal p.residual α β) = (1 - T 1) ^ k * f * P := by
      have hk : k ≤ L := by
        have := List.length_pos_iff.mpr hp
        simp only [L, order, wordWeight_eq]
        omega
      dsimp only [P]
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hk]
    filter_upwards [(eventually_all_finset P.coeff.support).mpr
      (fun t _ ↦ hf.agree hg (s - t))] with N hN
    rw [ite_eq_right hp, sub_eq_zero, he, he,
      AddMonoidAlgebra.coeff_mul_apply_right, AddMonoidAlgebra.coeff_mul_apply_right]
    simp only [Finsupp.sum, ← sub_eq_add_neg]
    exact Finset.sum_congr rfl fun t ht ↦ congrArg (· * P.coeff t) (hN t ht)

open Finset

/-- Extract the signed binomial convolution from a cleared Laurent coefficient. -/
theorem coeff_clear_pow_multiplier (f : LaurentPolynomial ℤ) (L : ℕ) (s : ℤ)
    : ((1 - T 1) ^ L * f).coeff s = ∑ a ∈ range (L+1), multiplier L a * f.coeff (s-a) := by
  rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [neg_pow, T_pow, mul_one, one_pow, mul_one, mul_right_comm _ (T ↑a),
    show (-1 : LaurentPolynomial ℤ) ^ a * ↑(L.choose a) = C (multiplier L a) by simp [multiplier],
    ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply]
  rw [sub_eq_add_neg, add_comm]

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
