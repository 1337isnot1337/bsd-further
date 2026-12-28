/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.ShaFiniteness.Green.Amb
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.RankCircuits.XL.North.Global

/-! # Fixed fields and finite orbits in ℂ -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open RankCircuits.XL

variable {K : Amb}

/-- Forgetting the algebra structure gives a complex automorphism fixing K. -/
private lemma fixes_of_gal (g : Gal(ℂ/K)) : Fixes g.toRingEquiv K :=
  fun z hz => g.commutes ⟨z,hz⟩

lemma isAlgebraic_of_finite_orbit {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : AutC, Fixes g K → g z ∈ s) : IsAlgebraic K z := by
  apply North.algebraic_of_finite_orbit
  exact hs.subset (Set.range_subset_iff.mpr fun g => h _ (fixes_of_gal g))

lemma mem_iff_fixed {z : ℂ} :
    z ∈ K ↔ ∀ g : AutC, Fixes g K → g z = z := by
  refine ⟨fun hz _ hg => hg _ hz, fun h => ?_⟩
  obtain ⟨x,rfl⟩ := North.of_gal_fixed K (x := z) fun g => h _ (fixes_of_gal g)
  exact x.property

variable {L : Amb} {g h : AutC}

lemma Fixes.mono (hg : Fixes g L) (e : K ≤ L) : Fixes g K :=
  fun x hx => hg x (e hx)

end OAI.NumberTheory.ShaFiniteness
