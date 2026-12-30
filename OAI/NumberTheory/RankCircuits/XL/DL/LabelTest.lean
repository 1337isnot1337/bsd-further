/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.DL.Spectrum

/-!
# A DL condition forces the spectral point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset

variable {q : Primes} {K : Type} [Field K]

namespace Strings

variable (S : Strings q) {V : Type} [AddCommGroup V] [Module K V] (r : Representation K (G q) V)

def scan (θ : K) : End K V := upSum r * ringSum (r S.D) (n q * m q) θ
def hide (θ : K) : End K V := ringSum (r S.B) (m q) θ

def Test (θ : K) : Prop := ∀ x, (∀ g, S.scan r θ (r g x) = 0) → S.hide r θ x = 0

end Strings

namespace Noble

open LinearMap

variable (N : Noble K q) (S : Strings q)

/-- Projection to D-character a combined (up to scaling) with U-fixed projection. -/
def comb (a : K) : End K N.V := spin (N.r S.D) (n q) a * upSum N.r

theorem comb_eigen {a} (ha : a ∈ circle K (n q)) : N.r S.D * N.comb S a = a • N.comb S a := by
  rw [comb, ← mul_assoc, mul_spin (N.D_pow S) ha, smul_mul_assoc]

variable [CharZero K]

theorem comb_sq {a} (ha : a ∈ circle K (n q))
    : N.comb S a * N.comb S a = (q.val : K) • N.comb S a := by
  -- The two averages commute, so we can square them separately.
  have d : Commute (upSum N.r) (N.r S.D) := (diag_upSum ..).symm
  have c : Commute (upSum N.r) (spin (N.r S.D) (n q) a) :=
    (Commute.sum_right _ _ _ fun i _ => (d.pow_right i).smul_right _).smul_right _
  have sq : upSum N.r * upSum N.r = (q.val : K) • upSum N.r := by
    nth_rw 1 [upSum]
    simp_rw [sum_mul, upper_upSum]
    rw [sum_const, card_univ, card_k, Nat.cast_smul_eq_nsmul]
  rw [comb, c.mul_mul_mul_comm, spin_idem (N.D_pow S) ha, sq, mul_smul_comm]

variable [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem trace_comb {a} (ha : a ∈ circle K (n q))
    : trace K N.V (N.comb S a) = (q.val : K) * (N.dev S (.inl a) : K) := by
  have each (i : Fin (n q))
      : trace K N.V ((N.r S.D) ^ i.val * upSum N.r)
        = q.val * trace K N.V ((N.r S.D) ^ i.val)
          + if i = 0 then n q * (N.χ (u q) - N.χ 1) else 0 := by
    rw [← map_pow, upSum, mul_sum, map_sum]
    simp_rw [← map_mul N.r]
    exact N.central.D_upper_total S _
  rw [comb, spin, ringSum, smul_mul_assoc, sum_mul, map_smul, smul_eq_mul, map_sum, dev,
    Int.cast_sub, Int.cast_natCast, Int.cast_natCast, freq_formula (N.D_pow S) ha,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp_rw [smul_mul_assoc,map_smul, smul_eq_mul,each,mul_add]
  rw [sum_add_distrib]
  simp_rw [mul_left_comm (a⁻¹ ^ _) (q.val : K)]
  rw [← mul_sum]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, Fin.val_zero, pow_zero, one_mul,
    N.χ_u S]
  have : (n q : K) ≠ 0 := NeZero.ne _
  field_simp
  ring

theorem point_comb {a} (ha : a ∈ circle K (n q)) (h : N.comb S a ≠ 0) : N.point S = a + a⁻¹ := by
  refine N.point_at S (x := .inl a) ?_
  have k : (Sum.inl a) ∈ slots K q := inl_mem_disjSum.mpr ha
  refine mem_filter.mpr ⟨k, ((N.rank_one_and_binary S).2 _ k).resolve_left ?_⟩
  intro z
  have nz : (q.val : K) ≠ 0 := NeZero.ne _
  let p := (q.val : K)⁻¹ • N.comb S a
  have idm : p * p = p := by
    unfold p
    rw [smul_mul_assoc, mul_smul_comm, N.comb_sq S ha, inv_smul_smul₀ nz]
  have e : p = 0 := by
    rw [← trace_idem_zero idm]
    simp [p, N.trace_comb S ha, z]
  exact h ((smul_eq_zero.mp e).resolve_left (inv_ne_zero nz))

omit [CharZero K] [IsAlgClosed K] in
/-- If D acts by a on the image of P, then D⁻¹ acts there by a⁻¹. -/
private theorem symm_eigen {P : End K N.V} {a : K} (ha : a ≠ 0)
    (e : N.r S.D * P = a • P) :
    (N.r S.D + N.r S.D⁻¹) * P = (a + a⁻¹) • P := by
  rw [add_mul, e, add_smul, add_right_inj, eq_comm, inv_smul_eq_iff₀ ha]
  rw [← mul_smul_comm, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem point_operator : (N.r S.D + N.r S.D⁻¹) * upSum N.r = N.point S • upSum N.r := by
  have e : ∑ a ∈ circle K (n q), N.comb S a = upSum N.r := by
    simp only [comb, ← sum_mul, sum_spin, one_mul]
  rw [← e, mul_sum, smul_sum]
  refine sum_congr rfl fun a ha => ?_
  by_cases z : N.comb S a = 0
  · rw [z, mul_zero, smul_zero]
  rw [N.point_comb S ha z]
  exact N.symm_eigen S (circle_ne ha) (N.comb_eigen S ha)

/-- Consequence of the DL constraint. -/
theorem test_point {θ} (h : S.Test N.r θ) (rt : θ ^ (n q * m q) = 1) : N.point S = θ + θ⁻¹ := by
  have nz : θ ≠ 0 := circle_ne (mem_circle.mpr rt)
  by_cases z : S.scan N.r θ = 0
  · have t : ringSum (N.r S.B) (m q) θ = 0 := by
      ext x
      exact h x (fun _ => by rw [z]; rfl)
    have g := mul_ringSum (N.B_pow S) θ
    rw [t, mul_zero, eq_comm, smul_eq_zero] at g
    have a : θ⁻¹ ∈ circle K (m q) :=
      circle_inv (mem_circle.mpr (sub_eq_zero.mp (g.resolve_right one_ne_zero)).symm)
    have hz : freq (N.r S.B) (m q) θ⁻¹ = 0 := by
      rw [freq, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      simp [spin, t]
    have lab : Sum.inr θ⁻¹ ∈ N.labels S :=
      mem_filter.mpr ⟨inr_mem_disjSum.mpr a, by simp [dev, N.rank_one S, hz]⟩
    simpa [color, add_comm] using N.point_at S lab
  · -- The scan lands in both the upper invariants and the θ⁻¹-eigenspace.
    have pow : (N.r S.D) ^ (n q * m q) = 1 := by rw [pow_mul, N.D_pow, one_pow]
    have d : N.r S.D * S.scan N.r θ = θ⁻¹ • S.scan N.r θ := by
      have c : Commute (N.r S.D) (upSum N.r) := diag_upSum ..
      rw [Strings.scan, ← mul_assoc, c.eq, mul_assoc, ringSum_eigen pow (mem_circle.mpr rt),
        mul_smul_comm]
    have w := N.symm_eigen S (inv_ne_zero nz) d
    rw [inv_inv, add_comm θ⁻¹, Strings.scan, ← mul_assoc, N.point_operator, smul_mul_assoc] at w
    exact smul_left_injective K z w

end Noble
end OAI.NumberTheory.RankCircuits.XL.DL
