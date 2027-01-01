/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Exact fundamental domains for countable group actions

A single finite sublevel suffices to select a minimum on each orbit.
Transport uses only the exact domain property, independently of the selection rule.
-/

namespace OAI.NumberTheory.RankCircuits.OrbitDomain

open MeasureTheory Set

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]

/-- Equivariance transfers the unique translating element to the preimage domain. -/
public theorem preimage_domain {D : Set X} {μ : Measure X}
    (hd : MeasurableSet D) (hu : ∀ x : X, ∃! g : G, g • x ∈ D)
    {T : X → X} (ht : Measurable T) (he : ∀ (g : G) x, T (g • x) = g • T x) :
    IsFundamentalDomain G (T ⁻¹' D) μ := by
  refine .mk' (hd.preimage ht).nullMeasurableSet fun x => ?_
  simpa only [mem_preimage, he] using hu (T x)

variable [Countable G] [MeasurableConstSMul G X]

/-- Select admissible orbit minima. Equal costs need only separate admissible
translates of the same point. The bound on the finite sublevel can depend on the point. -/
public theorem orbit_min {E : Set X} (hE : MeasurableSet E) {c : X → ℝ} (hc : Measurable c)
    (sep : ∀ x ∈ E, ∀ g : G, g • x ∈ E → c x = c (g • x) → g = 1)
    (hit : ∀ x : X, ∃ r : ℝ, {g : G | g • x ∈ E ∧ c (g • x) ≤ r}.Finite ∧
      ∃ g : G, g • x ∈ E ∧ c (g • x) ≤ r) :
    let D := {x | x ∈ E ∧ ∀ g : G, g • x ∈ E → c x ≤ c (g • x)}
    MeasurableSet D ∧ ∀ x : X, ∃! g : G, g • x ∈ D := by
  intro D
  constructor
  · simp only [D, imp_iff_not_or, ofPred_and, ofPred_forall, ofPred_or]
    refine hE.inter (MeasurableSet.iInter fun g => ?_)
    exact (hE.preimage (measurable_const_smul g)).compl.union
      (measurableSet_le hc (hc.comp (measurable_const_smul g)))
  intro x
  obtain ⟨r, hfin, hhit⟩ := hit x
  obtain ⟨g, ⟨hg, hgr⟩, hmin⟩ :=
    Set.exists_min_image _ (fun g : G => c (g • x)) hfin hhit
  -- Outside the sublevel the chosen cost is already bounded by r.
  have least (h : G) (hh : h • x ∈ E) : c (g • x) ≤ c (h • x) := by
    by_cases hr : c (h • x) ≤ r
    · exact hmin h ⟨hh, hr⟩
    · exact hgr.trans (le_of_not_ge hr)
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · intro k hk
    rw [← mul_smul] at hk ⊢
    exact least _ hk
  rintro h ⟨hh, hleast⟩
  have move : (h * g⁻¹) • (g • x) = h • x := by rw [mul_smul, inv_smul_smul]
  have rev : c (h • x) ≤ c (g • x) := by
    specialize hleast (g * h⁻¹)
    rw [mul_smul, inv_smul_smul] at hleast
    exact hleast hg
  apply mul_inv_eq_one.mp
  apply sep _ hg (h * g⁻¹)
  · rwa [move]
  · rw [move]
    exact (least h hh).antisymm rev

/-- Returning an equivariant image to an exact domain commutes with restriction
to an invariant event. The ambient pushforward can differ from the original measure. -/
public theorem map_return {D B : Set X} {μ : Measure X} [SMulInvariantMeasure G X μ]
    (hd : MeasurableSet D) (hu : ∀ x : X, ∃! g : G, g • x ∈ D)
    {T : X → X} (ht : Measurable T) (he : ∀ (g : G) x, T (g • x) = g • T x)
    (hb : MeasurableSet B) (hi : ∀ g : G, (fun x => g • x) ⁻¹' B = B)
    {R : X → X} (hrd : ∀ x, R x ∈ D) (hro : ∀ x, ∃ g : G, R x = g • x) :
    Measurable R ∧
      Measure.map (R ∘ T) (μ.restrict (D ∩ T ⁻¹' B)) = (μ.map T).restrict (D ∩ B) := by
  have rep (x : X) (g : G) (hg : g • x ∈ D) : R x = g • x := by
    obtain ⟨k, hk⟩ := hro x
    have hkd : k • x ∈ D := hk ▸ hrd x
    rw [hk, (hu x).unique hkd hg]
  have hr : Measurable R := by
    intro s hs
    have cover : R ⁻¹' s = ⋃ g : G, (fun x => g • x) ⁻¹' (s ∩ D) := by
      ext x
      rw [mem_preimage, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨g, hg⟩ := hro x
        refine ⟨g, ?_⟩
        change g • x ∈ s ∩ D
        rw [← hg]
        exact ⟨hx, hrd x⟩
      · rintro ⟨g, hsx, hdx⟩
        rwa [rep x g hdx]
    rw [cover]
    exact MeasurableSet.iUnion fun g => (hs.inter hd).preimage (measurable_const_smul g)
  have fixed (x : X) (hx : x ∈ D) : R x = x := by
    simpa using rep x 1 (by simpa using hx)
  have constant (g : G) (x : X) : R (g • x) = R x := by
    obtain ⟨k, hk⟩ := hro (g • x)
    rw [← mul_smul] at hk
    exact hk.trans (rep x (k * g) (hk ▸ hrd _)).symm
  refine ⟨hr, ?_⟩
  ext s hs
  have domain : IsFundamentalDomain G D μ := .mk' hd.nullMeasurableSet hu
  let A := T ⁻¹' (R ⁻¹' s ∩ B)
  have hA : MeasurableSet A := ((hs.preimage hr).inter hb).preimage ht
  have invariant (g : G) : (fun x => g • x) ⁻¹' A = A := by
    ext x
    have hB : g • T x ∈ B ↔ T x ∈ B := Set.ext_iff.mp (hi g) (T x)
    simp only [A, mem_preimage, mem_inter_iff, he, constant, hB]
  rw [Measure.map_apply (hr.comp ht) hs, Measure.restrict_apply' (hd.inter (hb.preimage ht)),
    Measure.restrict_apply hs, Measure.map_apply ht (hs.inter (hd.inter hb))]
  calc
    _ = μ (A ∩ D) := by
      congr 1
      ext x
      simp only [A, mem_inter_iff, mem_preimage, Function.comp_apply, and_assoc, and_comm]
    _ = μ (A ∩ T ⁻¹' D) := domain.measure_set_eq (preimage_domain hd hu ht he) hA invariant
    _ = _ := by
      congr 1
      ext x
      change (R (T x) ∈ s ∧ T x ∈ B) ∧ T x ∈ D ↔ T x ∈ s ∧ T x ∈ D ∧ T x ∈ B
      by_cases hx : T x ∈ D
      · simp [hx, fixed _ hx]
      · simp [hx]

end OAI.NumberTheory.RankCircuits.OrbitDomain
