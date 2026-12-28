/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Places

Let A be a local ring with maps to fields K and k. If k is algebraically
closed and the map to k is local, there is a k-place of K over A.
Choose a minimal valuation subring V containing the image of A and
centered over A. Any valuation on its residue field that is trivial on
the residue field of A would refine V. Minimality rules out any proper
refinement, so the residue field extension is algebraic.
This tool lets us specialize zeros of sections on proper objects.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Place

open IsLocalRing

variable {A K k : Type*} [CommRing A] [Field K] [Field k]

private theorem exists_minimal (f : A →+* K) (V₀ : ValuationSubring K) (h₀ : ∀ a, f a ∈ V₀)
    : ∃ V : ValuationSubring K, V ≤ V₀ ∧ Minimal (fun V => ∀ a, f a ∈ V) V := by
  refine zorn_ge_nonempty₀ {V : ValuationSubring K | ∀ a, f a ∈ V} (fun c hc hch _ _ => ?_) V₀ h₀
  let S := ⨅ V : c, V.val.toSubring
  have h (x : K) : x ∈ S ∨ x⁻¹ ∈ S := by
    simp only [S, Subring.mem_iInf, ValuationSubring.mem_toSubring]
    by_contra! h
    obtain ⟨⟨V, hV⟩, W, hW⟩ := h
    rcases hch.total V.property W.property with h | h
    · exact hV (h ((W.val.mem_or_inv_mem x).resolve_right hW))
    · exact hW (h ((V.val.mem_or_inv_mem x).resolve_left hV))
  exact ⟨.ofSubring S h, fun a => Subring.mem_iInf.mpr fun V => hc V.property a,
    fun V hV => iInf_le (fun W : c => W.val.toSubring) ⟨V, hV⟩⟩

/-- Pull a valuation ring of the residue field back through the residue map. -/
private theorem pullback_valuation (V : ValuationSubring K) (W : ValuationSubring (ResidueField V)) :
    ∃ U : ValuationSubring K, U ≤ V ∧ ∀ v : V, (v : K) ∈ U ↔ residue V v ∈ W := by
  let S := (W.toSubring.comap (residue V)).map V.subtype
  have mem (v : V) : V.subtype v ∈ S ↔ residue V v ∈ W :=
    ⟨fun ⟨_, h, e⟩ => V.subtype_injective e ▸ h, fun h => ⟨v, h, rfl⟩⟩
  -- Nonunits have residue zero. For units, reduction commutes with inversion.
  have test (v : V) : V.subtype v ∈ S ∨ (V.subtype v)⁻¹ ∈ S := by
    by_cases hv : IsUnit v
    · obtain ⟨u, rfl⟩ := hv
      rw [← map_units_inv V.subtype u, mem, mem, map_units_inv]
      exact W.mem_or_inv_mem _
    · left
      rw [mem, (residue_eq_zero_iff v).mpr hv]
      exact W.zero_mem
  refine ⟨.ofSubring S ?_, ?_, mem⟩
  · intro x
    rcases V.mem_or_inv_mem x with h | h
    · exact test ⟨x, h⟩
    · have hx : x⁻¹ ∈ S ∨ (x⁻¹)⁻¹ ∈ S := test ⟨x⁻¹, h⟩
      rwa [inv_inv, or_comm] at hx
  · rintro _ ⟨v, _, rfl⟩
    exact v.property

/-- A nonintegral residue would be omitted by a valuation ring containing
all integral residues. Its pullback contradicts minimality of `V`. -/
private theorem residue_integral (f : A →+* K) {V : ValuationSubring K}
    (hV : Minimal (fun V => ∀ a, f a ∈ V) V) {F : Type*} [Field F] [Algebra F (ResidueField V)]
    (hf : ∀ a, IsIntegral F (residue V ⟨f a, hV.1 a⟩)) :
    Algebra.IsIntegral F (ResidueField V) := by
  constructor
  intro x
  by_contra hx
  let C := (integralClosure F (ResidueField V)).toSubring
  obtain ⟨W, hC, hW⟩ := C.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
  obtain ⟨U, hU, mem⟩ := pullback_valuation V W
  have h : V ≤ U := hV.2 (fun a => (mem ⟨_, hV.1 a⟩).mpr (hC (hf a))) hU
  obtain ⟨v, rfl⟩ := residue_surjective x
  exact hW ((mem v).mp (h v.property))

/-- Existence of a place over a local base. -/
public theorem exists_place
    [IsLocalRing A] [IsAlgClosed k] (f : A →+* K) (g : A →+* k) [IsLocalHom g]
    : ∃ (V : ValuationSubring K) (i : A →+* V) (p : V →+* k),
      (∀ a, ↑(i a) = f a) ∧ (∀ a, p (i a) = g a) := by
  obtain ⟨V₀, h₀, hh₀⟩ := exists_factor_valuationRing f
  obtain ⟨V, hv, hmin⟩ := exists_minimal f V₀ h₀
  let i : A →+* V := f.codRestrict V.toSubring hmin.1
  have : IsLocalHom i := ⟨fun a h => hh₀.1 a (h.map (V.inclusion V₀ hv))⟩
  let := (ResidueField.map i).toAlgebra
  have : Algebra.IsIntegral (ResidueField A) (ResidueField V) :=
    residue_integral f hmin fun a => isIntegral_algebraMap (x := residue A a)
  have : Algebra.IsAlgebraic (ResidueField A) (ResidueField V) := Algebra.IsIntegral.isAlgebraic
  let := (ResidueField.lift g).toAlgebra
  let p : ResidueField V →ₐ[ResidueField A] k := IsAlgClosed.lift
  refine ⟨V, i, p.toRingHom.comp (residue V), fun _ => rfl, fun a => ?_⟩
  change p (residue V (i a)) = g a
  rw [← ResidueField.map_residue]
  exact p.commutes _

end OAI.NumberTheory.BSD.RADCOM.Place
