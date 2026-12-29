/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.North.Pole
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! # Automorphisms of the complex numbers -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

section prolongation
variable
  {R : Type*} (L : Type*)
  [CommRing R] [IsDomain R] [Field L] [Algebra R L] [Module.IsTorsionFree R L] [IsAlgClosed L]

lemma prolong_ring (g : R ≃+* R) :
    ∃ e : L ≃+* L, ∀ x : R, e (algebraMap R L x) = algebraMap R L (g x) := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let S := Algebra.adjoin R (Set.range (Subtype.val : t → L))
  let b : MvPolynomial t R ≃ₐ[R] S := ht.1.aevalEquiv
  let h := b.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv t g).trans b.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv L L h, fun x => ?_⟩
  have hh : h (algebraMap R S x) = algebraMap R S (g x) := by
    change b (MvPolynomial.mapEquiv _ _ (b.symm _)) = _
    rw [b.symm.commutes, ← b.commutes, MvPolynomial.mapEquiv_apply]
    exact congrArg b (MvPolynomial.map_C _ _)
  rw [IsScalarTower.algebraMap_apply R S L, IsAlgClosure.equivOfEquiv_algebraMap, hh,
    ← IsScalarTower.algebraMap_apply]

lemma prolong_alg {K : Type*} [CommRing K] [Algebra K R] [Algebra K L] [IsScalarTower K R L]
    (g : R ≃ₐ[K] R) :
    ∃ e : L ≃ₐ[K] L, ∀ x : R, e (algebraMap R L x) = algebraMap R L (g x) := by
  obtain ⟨e, he⟩ := prolong_ring L g.toRingEquiv
  change ∀ x, _ = algebraMap R L (g x) at he
  refine ⟨{ e with commutes' := ?_ }, he⟩
  intro x
  change e _ = _
  rw [IsScalarTower.algebraMap_apply K R L, he, g.commutes]

end prolongation

lemma surjective_resC : Surjective resC := by
  intro g
  obtain ⟨e, he⟩ := prolong_alg ℂ g
  exact ⟨e, DFunLike.ext _ _ fun x => arch.injective ((arch_resC e x).trans (he x))⟩

section fixed
open Polynomial
variable {K L : Type*} [Field K] [Field L] [IsAlgClosed L] [Algebra K L]

lemma move_add {x : L} (hx : Transcendental K x) (c : K) :
    ∃ g : Gal(L/K), g x = x + algebraMap K L c := by
  let i : K[X] →ₐ[K] L := aeval x
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K K[X] L := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  have : Module.IsTorsionFree K[X] L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact transcendental_iff_injective.mp hx
  obtain ⟨g, hg⟩ := prolong_alg L (algEquivAevalXAddC c)
  refine ⟨g, ?_⟩
  specialize hg X
  change g (aeval x X) = aeval x _ at hg
  simpa using hg

lemma algebraic_of_finite_orbit (K : Type*) [Field K] [Infinite K] [Algebra K L] {x : L}
    (h : (Set.range fun g : Gal(L/K) => g x).Finite) : IsAlgebraic K x := by
  by_contra hx
  exact (Set.infinite_range_of_injective
    (show Injective (fun c => x + algebraMap K L c) from fun _ _ he =>
      (algebraMap K L).injective (add_left_cancel he)))
    (h.subset (Set.range_subset_iff.mpr (fun c => move_add hx c)))

lemma of_gal_fixed (K : Type*) [Field K] [PerfectField K] [Algebra K L] {x : L}
    (h : ∀ g : Gal(L/K), g x = x) : ∃ k, algebraMap K L k = x := by
  have hx : IsAlgebraic K x := by
    by_contra hx
    obtain ⟨g, hg⟩ := move_add hx (1 : K)
    simp [h] at hg
  let y : algebraicClosure K L := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  have hy (g : Gal(algebraicClosure K L/K)) : g y = y := by
    obtain ⟨σ,hσ⟩ := prolong_alg L g
    exact (algebraMap _ L).injective ((hσ y).symm.trans (h σ))
  have : IsGalois K (algebraicClosure K L) := ⟨⟩
  obtain ⟨k,hk⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed y).mpr hy)
  exact ⟨k, congrArg Subtype.val hk⟩

end fixed

lemma isometry_gloc {p : Nat.Primes} (g : GLoc p) : Isometry g :=
  AddMonoidHomClass.isometry_of_norm _ (norm_gloc g)
