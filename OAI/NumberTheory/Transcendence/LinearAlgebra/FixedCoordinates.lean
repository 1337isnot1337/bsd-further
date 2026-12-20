/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OAI.NumberTheory.Transcendence
open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {I : Type*}

/-- Choose a basis of the dual among the coordinates. The corresponding primal
basis has only zeros and ones on these coordinates, so every action fixes it. -/
public theorem span_fixed_coordinates {S : Type*} (g : S → K →+* K)
    (f : I → Dual K V) (h : ∀ x : V, (∀ i, f i x = 0) → x = 0)
    (hg : ∀ s x, ∃ y, ∀ i, g s (f i x) = f i y) :
    Submodule.span K {x | ∀ s i, g s (f i x) = f i x} = ⊤ := by
  classical
  have hbot : (Submodule.span K (Set.range f)).dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun x hx => h x fun i =>
      (Submodule.mem_dualCoannihilator x).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
  have htop : Submodule.span K (Set.range f) = ⊤ := by
    have := congrArg Submodule.dualAnnihilator hbot
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.dualAnnihilator_bot] at this
  obtain ⟨t, ht, hsp, hli⟩ := exists_linearIndependent K (Set.range f)
  let d := Basis.mk hli (by rw [Subtype.range_coe, hsp, htop])
  let := Module.Finite.finite_basis d
  let b := d.dualBasis.map (evalEquiv K V).symm
  have hp (x : V) (j : t) : b.repr x j = j.val x := by
    unfold b
    rw [Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, Basis.dualBasis_repr]
    rw [show d j = j.val from Basis.mk_apply ..]
    rfl
  apply top_unique
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨j, rfl⟩ s i
  obtain ⟨y, hy⟩ := hg s (b j)
  have : y = b j := by
    apply b.repr.injective
    ext l
    obtain ⟨k, hk⟩ := ht l.property
    rw [hp y, ← hk, ← hy, hk, ← hp]
    simp [Finsupp.single_apply]
  rw [hy, this]

end OAI.NumberTheory.Transcendence
