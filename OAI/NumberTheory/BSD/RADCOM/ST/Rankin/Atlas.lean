/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
public import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
import OAI.NumberTheory.BSD.RADCOM.ST.Rankin.Euler
import OAI.NumberTheory.RankCircuits.XL.Classic.Notes
import Mathlib.NumberTheory.ModularForms.Bounds

/-!
# Atlas weak Rankin bound
-/

noncomputable section

open Filter Set CongruenceSubgroup
open OAI.NumberTheory.RankCircuits.XL.Classic

namespace OAI.NumberTheory.BSD.RADCOM.ST.Rankin

private def number (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s, p.val

private lemma dvd_number (p : Nat.Primes) (s : Finset Nat.Primes) :
    p.val ∣ number s ↔ p ∈ s := by
  rw [number, p.property.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hd⟩
    rwa [show p = q from Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property q.property).mp hd)]
  · exact fun hp => ⟨p,hp,dvd_rfl⟩

private lemma number_inj : Function.Injective number := by
  intro s t h
  exact Finset.ext fun p => by rw [← dvd_number, ← dvd_number, h]

variable (A : Atlas)

private lemma coeff_number (s : Finset Nat.Primes) :
    A.coeff (number s) = ∏ p ∈ s, A.trace p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [number, A.coeff_one]
  | @insert p s hp ih =>
    have cop : Nat.Coprime p.val (number s) := by
      rwa [p.property.coprime_iff_not_dvd, dvd_number]
    rw [show number (insert p s) = p.val * number s from Finset.prod_insert hp,
      Finset.prod_insert hp, A.coeff_mul cop, A.coeff_prime, ih]

private lemma weight_product (s : Finset Nat.Primes) :
    ∏ p ∈ s, ((A.trace p : ℝ) / p.val)^2 =
      ((A.coeff (number s) : ℝ) / number s)^2 := by
  rw [coeff_number, number, Finset.prod_pow, Finset.prod_div_distrib]
  push_cast
  rfl

/-- The weight-two cusp form gives a quadratic bound on the sum of squared coefficients. -/
private lemma mean_square (h : A.Strong) :
    ∃ C : ℝ, ∀ M : ℕ, ∑ n ∈ Finset.range M, (A.coeff n : ℝ) ^ 2 ≤ C * M ^ 2 := by
  obtain ⟨N, hN⟩ := h
  have : NeZero N := ⟨hN.pos.ne'⟩
  obtain ⟨f, hf, -⟩ := hN.cusp
  have period : 1 ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have coeff (n : ℕ) : (A.coeff n : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n :=
    ModularFormClass.qExpansion_coeff_unique (f := f) one_pos period hf n
  obtain ⟨C, hC⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods
      (k := 2) f one_pos period
  refine ⟨C, fun M => ?_⟩
  simpa only [← coeff, Complex.norm_intCast, sq_abs] using hC M

private lemma band (h : A.Strong) :
    Band (fun p => ((A.trace p : ℝ) / p.val)^2) Set.univ := by
  obtain ⟨C, hC⟩ := mean_square A h
  have hC₀ : 0 ≤ C := by simpa using hC 1
  refine ⟨2, one_lt_two, C * 4 ^ 2, ?_⟩
  intro x hx W hW
  have bounds (s) (hs : s ∈ W) : (number s : ℝ) ∈ Ico x (2 * x) := by
    simpa [number] using (hW s hs).2
  -- For each index n in the band, n + 1 ≤ 2n < 4x.
  have sub : W.image number ⊆ Finset.range ⌊4 * x⌋₊ := by
    intro n hn
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hn
    have one : (1 : ℝ) ≤ number s :=
      Nat.one_le_cast.mpr (Nat.cast_pos.mp (hx.trans_le (bounds s hs).1))
    rw [Finset.mem_range, ← Nat.succ_le_iff, Nat.le_floor_iff (by positivity)]
    push_cast
    linarith [(bounds s hs).2]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ W.image number, (A.coeff n : ℝ) ^ 2 := by
      rw [Finset.sum_image number_inj.injOn]
      refine Finset.sum_le_sum fun s hs => ?_
      have hn := (bounds s hs).1
      have hn₀ := hx.trans_le hn
      rw [weight_product, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
      gcongr
    _ ≤ ∑ n ∈ Finset.range ⌊4 * x⌋₊, (A.coeff n : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
    _ ≤ C * (⌊4 * x⌋₊ : ℝ) ^ 2 := hC _
    _ ≤ C * (4 * x) ^ 2 := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = x ^ 2 * (C * 4 ^ 2) := by ring

public theorem rankinBound_of_atlas
    (h : A.Strong) (a : Nat.Primes → ℤ) (he : ∀ᶠ p in cofinite, a p = A.trace p)
    : RankinBound a :=
  rankinBound_congr (rankinBound_of_band _ (band A h)) he

end OAI.NumberTheory.BSD.RADCOM.ST.Rankin
