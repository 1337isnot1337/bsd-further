/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Scaling to a real-valued budget

Real budgets at finitely many exceptional primes are rounded to powers
of the rational primes; this has an explicit total cost.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open Filter
namespace OAI.NumberTheory.ShaFiniteness

open Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The rounding allowance is one `log p` above each prime in `S` and zero elsewhere. -/
def modulus (S : Finset Nat.Primes) : Divisor K :=
  ∑ p ∈ S, (arch (log p.val) - prin (p.val : K))

theorem modulus_deg (S : Finset Nat.Primes) :
    (modulus (K := K) S).deg = ∑ p ∈ S, log p.val := by
  simp [modulus]

theorem modulus_arch (S : Finset Nat.Primes) (σ : Arch K) :
    modulus S (.arch σ) = 0 := by
  simp [modulus, prin_apply]

theorem modulus_fin (S : Finset Nat.Primes) {p : Nat.Primes} (e : FinEmb K p) :
    modulus S (.fin ⟨p, e⟩) = if p ∈ S then log p.val else 0 := by
  simp only [modulus, Divisor.sum_apply, Divisor.sub_apply, arch_fin, prin_apply,
    Place.fin_abs, map_natCast, zero_sub]
  rw [Finset.sum_eq_ite p]
  · rw [cp_norm_p, log_inv, neg_neg]
  · intro q _ hqp
    rw [cp_norm_nat_unit.mpr, log_one, neg_zero]
    exact fun hd => hqp (Subtype.ext ((q.property.dvd_iff_eq p.property.ne_one).mp hd))

/--
Dominate a real-valued adelic budget by a divisor, at the cost of a
logarithm for each prime at which rounding might be needed.
-/
theorem exists_budget_divisor
    (f : Place K → ℝ)
    (hf : ∀ᶠ v in cofinite, f v = 0) (hc : ∀ v w : Place K, v.abs = w.abs → f v = f w)
    (S : Finset Nat.Primes) (hr : ∀ p ∉ S, ∀ e : FinEmb K p, ∃ x : K, ‖e x‖ = exp (f (.fin ⟨p, e⟩)))
    : ∃ D : Divisor K, (∀ v, f v ≤ D v) ∧ D.deg ≤ psum f + ∑ p ∈ S, log p.val := by
  -- Use the modulus both as the local rounding step and as the bound on the error.
  let M := modulus (K := K) S
  -- Each summand is the nonnegative divisor of costs for 1/p.
  have nonneg : 0 ≤ M := by
    simp only [M, modulus, ← bill_natCast, ← bill_inv]
    exact Finset.sum_nonneg fun _ _ => bill_nonneg _
  let g (v : Place K) := if M v = 0 then f v else (⌈f v / M v⌉ : ℤ) * M v
  have hg : ∀ᶠ v in cofinite, g v = 0 := by
    filter_upwards [hf] with v hv
    simp [g, hv]
  have hgc : ∀ {v w : Place K}, v.abs = w.abs → g v = g w := by
    intro v w h
    simp only [g, M.consistent h, hc v w h]
  have hgr : ∀ v : FinPlace K, ∃ x : K, ‖v.2 x‖ = exp (g (.fin v)) := by
    intro v
    unfold g
    split
    · rename_i h
      rcases v with ⟨p, e⟩
      simp only [M, modulus_fin, ite_eq_right_iff] at h
      exact hr p (fun hp => p.property.log_ne_zero (h hp)) e
    · -- At this place the rounded value comes from an integer multiple of M.
      have scale (n : ℤ) : (n • M) (.fin v) = (n : ℝ) * M (.fin v) := by
        rw [← zsmul_eq_mul]
        exact map_zsmul (eval (.fin v)) n M
      rw [← scale]
      exact Divisor.realized _ v
  have bounds (v : Place K) : f v ≤ g v ∧ g v ≤ f v + M v := by
    have hM : 0 ≤ M v := nonneg v
    rcases hM.eq_or_lt with hm | hm
    · simp [g, hm.symm]
    · simp only [g, ite_eq_right hm.ne']
      refine ⟨(div_le_iff₀ hm).mp (Int.le_ceil _), ?_⟩
      rw [← le_div_iff₀ hm, add_div, div_self hm.ne']
      exact (Int.ceil_lt_add_one _).le
  let D : Divisor K := ⟨g, hg, hgc, hgr⟩
  refine ⟨D, fun v => (bounds v).1, ?_⟩
  -- The divisor D - M lies below f at every place.
  rw [← modulus_deg (K := K), ← sub_le_iff_le_add, ← deg_sub]
  refine psum_mono (D - M).cofinite hf fun v => ?_
  rw [Divisor.sub_apply, sub_le_iff_le_add]
  exact (bounds v).2

end OAI.NumberTheory.ShaFiniteness
