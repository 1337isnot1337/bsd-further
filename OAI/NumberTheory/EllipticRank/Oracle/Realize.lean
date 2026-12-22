/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Oracle.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Growth

namespace Oracle

@[internal] def applyForm (σ : Hy Form) (f : Read) : ℝˢ := ★(σ f)

namespace Observer
variable {full : Prop} (ω : Observer full) {I : Obj}

/-- Realize one reader together with a testable list of readers. -/
theorem seeAll [Testable I] (g : Read) (f : I ⟶ᵢ Read) :
    ∃ σ, ω.eval g = applyForm σ g ∧ ∀ i, ω.eval (f i) = applyForm σ (f i) := by
  classical
  obtain ⟨s,hs,h⟩ := fits_range (★(f) : I ⟶ᵢ fixed Reader)
  obtain ⟨σ,_,_,e⟩ := ω.realize _ _ ((fits_singleton (★(g) : Hy Reader)).union hs) fits_empty
  refine ⟨σ,e g (by standardize; simp),fun i => e _ ?_⟩
  standardize with h
  exact Finset.mem_union_right _ ((h _).mpr ⟨i,rfl⟩)

@[legal] theorem legal_eval : Legal ω.eval := by
  legal_intro I f hf
  obtain ⟨f,rfl⟩ := hf.internal
  obtain ⟨σ,_,hσ⟩ := ω.seeAll (iconst _ 0) f
  rw [funext hσ]
  legal

end Observer
end Oracle
end OAI.NumberTheory.RankCircuits.NSA
