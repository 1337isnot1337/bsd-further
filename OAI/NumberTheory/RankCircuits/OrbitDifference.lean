/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Multiplicity

/-! # Forward differences along the orbit of `D + 1` -/

public section

namespace OAI.NumberTheory.RankCircuits.OrbitDifference

open Module (End)
open Finset fwdDiff

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
  (D : End R M) {x : M} {p : ℕ}

/-- Taking a difference along the orbit applies the augmentation to its initial value. -/
lemma fwdDiff_iter_orbit (x : M) (k : ℕ) :
    Δ_[1]^[k] (fun i : ℕ => ((D + 1) ^ i) x) =
      fun i => ((D + 1) ^ i) ((D ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    rw [fwdDiff, pow_succ, End.mul_apply, LinearMap.add_apply, End.one_apply,
      map_add, add_sub_cancel_right, pow_succ' D, End.mul_apply]

lemma orbit_eq_sum (x : M) (n : ℕ) :
    ((D + 1) ^ n) x = ∑ k ∈ range (n + 1), n.choose k • (D ^ k) x := by
  simpa only [smul_eq_mul, mul_one, zero_add, fwdDiff_iter_orbit, pow_zero, End.one_apply]
    using shift_eq_sum_fwdDiff_iter 1 (fun i : ℕ => ((D + 1) ^ i) x) n 0

lemma sum_orbit (x : M) (n : ℕ) :
    ∑ i ∈ range n, ((D + 1) ^ i) x =
      ∑ k ∈ range n, n.choose (k + 1) • (D ^ k) x := by
  simpa only [smul_eq_mul, mul_one, zero_add, fwdDiff_iter_orbit, pow_zero, End.one_apply]
    using sum_range_shift_eq_sum_fwdDiff_iter 1 (fun i : ℕ => ((D + 1) ^ i) x) 0 n

/-- A single truncation works for the entire orbit exactly when its next coefficient vanishes. -/
lemma orbit_truncation_iff (x : M) (d : ℕ) :
    (∀ n : ℕ, ((D + 1) ^ n) x = ∑ k ∈ range d, n.choose k • (D ^ k) x) ↔
      (D ^ d) x = 0 := by
  constructor
  · intro h
    have hd := h d
    rw [orbit_eq_sum, sum_range_succ, Nat.choose_self, one_smul] at hd
    exact add_left_cancel (hd.trans (add_zero _).symm)
  · intro hd n
    rw [orbit_eq_sum]
    apply sum_congr_of_eq_on_inter
    · intro k _ hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (mt mem_range.mpr hk))
      rw [add_comm d, pow_add, End.mul_apply, hd, map_zero, smul_zero]
    · intro k _ hk
      have hnk : n < k := not_lt.mp (mt mem_range.mpr hk)
      rw [Nat.choose_eq_zero_of_lt hnk, zero_smul]
    · intro k _ _
      rfl

/-- The norm of the first difference telescopes to the displacement after `n` steps. -/
lemma sum_orbit_diff (x : M) (n : ℕ) :
    ∑ i ∈ range n, ((D + 1) ^ i) (D x) = ((D + 1) ^ n) x - x := by
  have h := sum_range_sub (fun i => ((D + 1) ^ i) x) n
  simpa only [pow_succ, End.mul_apply, LinearMap.add_apply, End.one_apply, map_add,
    add_sub_cancel_right, pow_zero] using h

/-- On a vector killed by `p`, only the last term of the prime power norm survives. -/
lemma sum_orbit_prime_pow (hp : p.Prime) (hx : p • x = 0) (n : ℕ) :
    ∑ i ∈ range (p ^ n), ((D + 1) ^ i) x = (D ^ (p ^ n - 1)) x := by
  have hpos := pow_pos hp.pos n
  rw [sum_orbit, sum_eq_single_of_mem (p ^ n - 1) (mem_range.mpr (by omega))]
  · rw [Nat.sub_add_cancel hpos, Nat.choose_self, one_smul]
  · intro k _ hk
    obtain ⟨c, hc⟩ := hp.dvd_choose_pow (Nat.succ_ne_zero k) (show k + 1 ≠ p ^ n by omega)
    rw [hc, mul_comm, mul_smul, ← map_nsmul, hx, map_zero, smul_zero]

lemma orbit_sub_prime_pow (hp : p.Prime) (hx : p • D x = 0) (n : ℕ) :
    ((D + 1) ^ (p ^ n)) x - x = (D ^ (p ^ n)) x := by
  rw [← sum_orbit_diff, sum_orbit_prime_pow D hp hx, ← End.mul_apply, ← pow_succ,
    Nat.sub_add_cancel (pow_pos hp.pos n)]

lemma period_iff_kill (hp : p.Prime) (hx : p • D x = 0) (n : ℕ) :
    ((D + 1) ^ (p ^ n)) x = x ↔ (D ^ (p ^ n)) x = 0 := by
  rw [← orbit_sub_prime_pow D hp hx, sub_eq_zero]

/-- After removing the leading term of the prime norm, all coefficients are
divisible by `p`. The constant coefficient of the quotient is one. -/
private lemma norm_factor (hp : p.Prime) :
    ∃ Q : End R M, Commute D Q ∧
      ∀ x : M, ∑ i ∈ range p, ((D + 1) ^ i) x = 0 →
        (D ^ (p - 1)) x = -(p • (x + D (Q x))) := by
  let Q : End R M := ∑ k ∈ range (p - 2), (p.choose (k + 2) / p) • (D ^ k)
  refine ⟨Q, ?_, ?_⟩
  · apply Commute.sum_right
    intro k _
    exact ((Commute.refl D).pow_right k).smul_right _
  intro x hz
  have two := hp.two_le
  have middle :
      ∑ k ∈ range (p - 2), p.choose (k + 2) • (D ^ (k + 1)) x = p • D (Q x) := by
    unfold Q
    rw [LinearMap.sum_apply, map_sum, Finset.smul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have hdvd := hp.dvd_choose_self (show k + 2 ≠ 0 by omega) (by omega)
    rw [LinearMap.smul_apply, map_nsmul, ← mul_smul, Nat.mul_div_cancel' hdvd,
      pow_succ' D, End.mul_apply]
  -- Separate the leading term and then the constant term.
  have last : range p = range (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.pos]
  have first : range (p - 1) = range (p - 2 + 1) := by
    rw [show p - 2 + 1 = p - 1 by omega]
  rw [sum_orbit, last, sum_range_succ, Nat.sub_add_cancel hp.pos, Nat.choose_self,
    one_smul, first, sum_range_succ', Nat.choose_one_right, pow_zero, End.one_apply,
    middle, add_comm _ (p • x), ← smul_add] at hz
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact hz

/-- Cancel `1 + DQ` on a vector killed by a power of `D`. Descending through
the powers of `D` implements the finite geometric inverse on its cyclic submodule. -/
private lemma cancel_factor {Q : End R M} (hQ : Commute D Q) {r : ℕ}
    (hnil : (D ^ r) x = 0) (h : x + D (Q x) = 0) : x = 0 := by
  have comm (y : M) : D (Q y) = Q (D y) := LinearMap.congr_fun hQ.eq y
  induction r generalizing x with
  | zero =>
    rw [pow_zero, End.one_apply] at hnil
    exact hnil
  | succ r ih =>
    rw [pow_succ, End.mul_apply] at hnil
    have hd : D x = 0 := by
      apply ih hnil
      rw [← comm, ← map_add, h, map_zero]
    rw [comm, hd, map_zero, add_zero] at h
    exact h

private lemma norm_ker_one_iff (hp : p.Prime)
    (hz : ∑ i ∈ range p, ((D + 1) ^ i) x = 0) :
    (D ^ (p - 1)) x = 0 ↔ p • x = 0 := by
  obtain ⟨Q, hQ, factor⟩ := norm_factor D hp
  have heq := factor x hz
  rw [smul_add, ← map_nsmul, ← map_nsmul] at heq
  constructor
  · intro hn
    have hnil : (D ^ (p - 1)) (p • x) = 0 := by
      rw [map_nsmul, hn, smul_zero]
    apply cancel_factor D hQ hnil
    rw [hn, eq_comm, neg_eq_zero] at heq
    exact heq
  · intro ht
    rw [heq, ht, map_zero, map_zero, add_zero, neg_zero]

/-- On the kernel of the prime cyclic norm, `p - 1` differences remove
exactly one power of `p` from the torsion bound. -/
lemma norm_ker_iff (hp : p.Prime) (hz : ∑ i ∈ range p, ((D + 1) ^ i) x = 0) (e : ℕ) :
    (D ^ ((p - 1) * e)) x = 0 ↔ p ^ e • x = 0 := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    let k := (p - 1) * e
    have comm : Commute D (D + 1) := (Commute.refl D).add_right (Commute.one_right D)
    have hpow : ∑ i ∈ range p, ((D + 1) ^ i) ((D ^ k) x) = 0 := by
      have h := congrArg (D ^ k) hz
      rw [map_sum, map_zero] at h
      refine Eq.trans (sum_congr rfl ?_) h
      intro i _
      exact LinearMap.congr_fun ((comm.pow_left k).pow_right i).eq.symm x
    have hmul : ∑ i ∈ range p, ((D + 1) ^ i) (p • x) = 0 := by
      simp only [map_nsmul, ← Finset.smul_sum, hz, smul_zero]
    rw [Nat.mul_succ, add_comm, pow_add, End.mul_apply, norm_ker_one_iff D hp hpow,
      ← map_nsmul, ih hmul, pow_succ, mul_smul]

end OAI.NumberTheory.RankCircuits.OrbitDifference
