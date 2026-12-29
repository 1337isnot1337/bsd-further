/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Residue
import Mathlib.Algebra.Module.MinimalAxioms

/-!
# The ℤp-module structure on a p-primary abelian group
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace Primary
open Nat (Primes)
open Auto

variable {p : Primes} {M N : Type*} [AddCommGroup M] [AddCommGroup N]

variable (p) in
lemma nsmul_congr {x : M} {k m n : ℕ}
    (hx : (p.val ^ k : ℕ) • x = 0)
    (h : (m : ZMod (p.val ^ k)) = ↑n) : m • x = n • x := by
  rw [nsmul_eq_nsmul_iff_modEq]
  exact ((ZMod.natCast_eq_natCast_iff ..).mp h).of_dvd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)

lemma exists_module (p : Primes) (h : ∀ x : M, ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0) :
    Nonempty (Module ℤ_[p] M) := by
  classical
  -- Define the action at the smallest exponent killing x. Every larger
  -- exponent gives the same action, so the laws can be checked at a common level.
  let : SMul ℤ_[p] M := ⟨fun a x => (residue p (Nat.find (h x)) a).val • x⟩
  have act {x : M} {k : ℕ} (hx : (p.val ^ k : ℕ) • x = 0) (a : ℤ_[p]) :
      a • x = (residue p k a).val • x := by
    apply nsmul_congr p (Nat.find_spec (h x))
    rw [ZMod.natCast_zmod_val, ← castHom_residue p (Nat.find_min' (h x) hx)]
    exact ZMod.cast_eq_val _
  refine ⟨Module.ofMinimalAxioms ?_ ?_ ?_ ?_⟩
  · intro a x y
    obtain ⟨k, hx⟩ := h x
    obtain ⟨l, hy⟩ := h y
    have ex : (p.val ^ (k+l) : ℕ) • x = 0 := by rw [pow_add, mul_comm, mul_smul, hx, smul_zero]
    have ey : (p.val ^ (k+l) : ℕ) • y = 0 := by rw [pow_add, mul_smul, hy, smul_zero]
    have e : (p.val ^ (k+l) : ℕ) • (x+y) = 0 := by rw [smul_add, ex, ey, add_zero]
    rw [act e, act ex, act ey, smul_add]
  · intro a b x
    obtain ⟨k, hx⟩ := h x
    rw [act hx, act hx a, act hx b, ← add_smul]
    exact nsmul_congr p hx (by simp)
  · intro a b x
    obtain ⟨k, hx⟩ := h x
    have e : (p.val ^ k : ℕ) • (b • x) = 0 := by rw [act hx, smul_comm, hx, smul_zero]
    rw [act hx, act e, act hx b, ← mul_smul]
    exact nsmul_congr p hx (by simp)
  · intro x
    obtain ⟨k, hx⟩ := h x
    rw [act hx]
    exact (nsmul_congr p hx (n := 1) (by simp)).trans (one_smul ℕ x)

/-- A ℤp-module structure on a p-primary group. -/
abbrev module (p : Primes) (h : ∀ x : M, ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0) : Module ℤ_[p] M :=
  Classical.choice (exists_module p h)

variable [Module ℤ_[p] M] [Module ℤ_[p] N]

variable (p) in
lemma smul_congr {x : M} {k : ℕ} {a b : ℤ_[p]}
    (hx : (p.val ^ k : ℕ) • x = 0)
    (h : residue p k a = residue p k b) : a • x = b • x := by
  obtain ⟨c, hc⟩ := (residue_eq_iff ..).mp h
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, hx, smul_zero]

lemma smul_eq_residue {x : M} {k : ℕ} (a : ℤ_[p]) (hx : (p.val ^ k : ℕ) • x = 0) :
    a • x = (residue p k a).val • x := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
  exact smul_congr p hx (by simp)

lemma map_smul {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (a : ℤ_[p]) {x : M} (hx : ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0) :
    f (a • x) = a • f x := by
  obtain ⟨k, hx⟩ := hx
  rw [smul_eq_residue a hx, map_nsmul]
  exact (smul_eq_residue a (by rw [← map_nsmul, hx, map_zero])).symm

end Primary
end OAI.NumberTheory.RankCircuits.XL.Analytic
