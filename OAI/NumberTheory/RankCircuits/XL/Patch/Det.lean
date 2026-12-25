/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Wash
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
A determinant trick for a finite module X over a commutative algebra.
Let ev be an augmentation to the base ring. Suppose S has at most B
elements and every nonzero x has some nonzero multiple in S. If c kills
the ev-eigenspace, an annihilator of X evaluates to c^B.

Choose one character per element of S to generate the dual module.
Multiplication by c on the dual has a matrix on these generators with
entries in ker(ev). Its characteristic polynomial specializes to T^|S|.
Cayley-Hamilton gives an annihilator by evaluation at c. Multiplying by
the remaining power of c gives the required exponent B.
-/

namespace OAI.NumberTheory.RankCircuits.XL.Wash

noncomputable section
variable {p : Nat.Primes}
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {X : Type} [AddCommGroup X] [Module ℤ_[p] X]
variable (ev : A →ₐ[ℤ_[p]] ℤ_[p]) (act : A →ₐ[ℤ_[p]] Module.End ℤ_[p] X)

private theorem ann
    [Finite X]
    (S : AddSubgroup (AddChar X ℂ)) (χ : AddChar X ℂ) (h : ∀ x, (∀ ψ ∈ S, ψ x = 1) → χ x = 1)
    : χ ∈ S := by
  rw [← QuotientAddGroup.eq_zero_iff]
  change (QuotientAddGroup.mk' S) χ = 0
  rw [← AddChar.forall_apply_eq_zero]
  intro τ
  obtain ⟨x, hx⟩ := AddChar.doubleDualEmb_bijective.2 (τ.compAddMonoidHom (QuotientAddGroup.mk' S))
  have hx' (ψ : AddChar X ℂ) : ψ x = τ (QuotientAddGroup.mk' S ψ) := DFunLike.congr_fun hx ψ
  rw [← hx']
  apply h
  intro ψ hψ
  have : QuotientAddGroup.mk' S ψ = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hψ
  rw [hx', this]
  simp

/-- Characters of X, with A acting through the argument. -/
private abbrev dual : Module A (AddChar X ℂ) where
  smul a χ := χ.compAddMonoidHom (act a).toAddMonoidHom
  one_smul χ := by ext x; change χ (act 1 x) = _; simp
  mul_smul a b χ := by
    ext x; change χ (act (a * b) x) = χ (act b (act a x)); rw [mul_comm, map_mul]; rfl
  smul_zero a := by ext x; rfl
  smul_add a χ ψ := by ext x; rfl
  add_smul a b χ := by
    ext x; change χ (act (a + b) x) = χ (act a x) * χ (act b x)
    rw [map_add, LinearMap.add_apply, AddChar.map_add_eq_mul]
  zero_smul χ := by ext x; change χ (act 0 x) = _; simp

public theorem det_trick
    [Finite X]
    (S : Set X) (B : ℕ) (hB : Nat.card S ≤ B)
    (sep : ∀ x : X, x ≠ 0 → ∃ a, act a x ∈ S ∧ act a x ≠ 0)
    (c : ℤ_[p]) (fail : ∀ x : X, (∀ a, act a x = ev a • x) → c • x = 0)
    : ∃ f, ev f = c ^ B ∧ act f = 0 := by
  classical
  let := dual act
  have smul (a : A) (χ : AddChar X ℂ) (x) : (a • χ) x = χ (act a x) := rfl
  let d := algebraMap ℤ_[p] A c
  let I := RingHom.ker ev
  have H (x : S) : ∃ χ : AddChar X ℂ, x.val ≠ 0 → χ x.val ≠ 1 := by
    by_cases h : x.val = 0
    · exact ⟨0, fun hn => (hn h).elim⟩
    obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr h
    exact ⟨χ, fun _ => hχ⟩
  choose τ hτ using H
  have gen : Submodule.span A (Set.range τ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun χ =>
      ann (Submodule.span A _).toAddSubgroup χ fun x hx => ?_
    suffices x = 0 by simp [this]
    by_contra h
    obtain ⟨a, ha, hne⟩ := sep x h
    exact hτ ⟨_, ha⟩ hne (hx _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨_, rfl⟩)))
  have small (χ : AddChar X ℂ) : d • χ ∈ I • (⊤ : Submodule A (AddChar X ℂ)) := by
    refine ann (I • (⊤ : Submodule A (AddChar X ℂ))).toAddSubgroup _ fun x hx => ?_
    rw [smul, act.commutes, Module.algebraMap_end_apply, fail, AddChar.map_zero_eq_one]
    intro a
    rw [← sub_eq_zero]
    apply AddChar.forall_apply_eq_zero.mp
    intro ψ
    have := hx _ (Submodule.smul_mem_smul (r := a - algebraMap ℤ_[p] A (ev a)) (n := ψ)
      (show _ ∈ RingHom.ker ev by simp) trivial)
    rwa [smul, map_sub, LinearMap.sub_apply, act.commutes, Module.algebraMap_end_apply] at this
  -- Use the chosen generators directly, even when they are dependent.
  let := Fintype.ofFinite S
  obtain ⟨M, represents, entries⟩ :=
    Matrix.isRepresentation.toEnd_exists_mem_ideal A τ gen
      (algebraMap A (Module.End A (AddChar X ℂ)) d) I (by
        rintro _ ⟨χ, rfl⟩
        exact small χ)
  let P := M.val.charpoly
  have he : ev (P.eval d) = c ^ Nat.card S := by
    have hz : M.val.map (ev : A →+* ℤ_[p]) = 0 := Matrix.ext fun i j => entries i j
    have hP : P.map (ev : A →+* ℤ_[p]) = Polynomial.X ^ Nat.card S := by
      rw [← Matrix.charpoly_map, hz, Matrix.charpoly_zero, Nat.card_eq_fintype_card]
    simpa [hP, d] using
      (Polynomial.eval_map_apply (f := (ev : A →+* ℤ_[p])) (p := P) d).symm
  have zero : Polynomial.aeval M P = 0 := by
    apply Subtype.ext
    rw [Polynomial.aeval_subalgebra_coe, Matrix.aeval_self_charpoly, Subalgebra.coe_zero]
  have ha : act (P.eval d) = 0 := by
    have kills := congrArg (Matrix.isRepresentation.toEnd A τ gen) zero
    rw [← Polynomial.aeval_algHom_apply, represents, Polynomial.aeval_algebraMap_apply,
      map_zero] at kills
    ext x
    apply AddChar.forall_apply_eq_zero.mp
    intro χ
    exact DFunLike.congr_fun (DFunLike.congr_fun kills χ) x
  refine ⟨P.eval d * d ^ (B - Nat.card S), ?_, by rw [map_mul, ha, zero_mul]⟩
  rw [map_mul, map_pow, he, ev.commutes, Algebra.algebraMap_self_apply, ← pow_add,
    Nat.add_sub_of_le hB]

end
end OAI.NumberTheory.RankCircuits.XL.Wash
