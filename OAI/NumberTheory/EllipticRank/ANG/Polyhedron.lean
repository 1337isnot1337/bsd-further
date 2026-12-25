/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Apex.Wind.Faces

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

-- Compare OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Match's Motzkin lemma; using explicit
-- upper/lower indexing here, avoiding that additional dependency.

open Set
open scoped Classical
variable
  {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Cut out by finitely many linear inequalities. -/
def PolyCone (s : Set A) := ∃ T : Finset (A →L[ℝ] ℝ), ∀ x, x ∈ s ↔ ∀ f ∈ T, f x ≤ 0

namespace PolyCone

lemma half (f : A →L[ℝ] ℝ) : PolyCone {x | f x ≤ 0} :=
  ⟨{f}, by simp⟩

lemma inter {s t : Set A} (h : PolyCone s) (j : PolyCone t) :
    PolyCone (s ∩ t) := by
  obtain ⟨F,h⟩ := h
  obtain ⟨G,j⟩ := j
  exact ⟨F ∪ G, by simp [h,j,or_imp,forall_and]⟩

lemma preimage {s : Set A} (h : PolyCone s) (g : B →L[ℝ] A) :
    PolyCone (g ⁻¹' s) := by
  obtain ⟨F,h⟩ := h
  exact ⟨F.image (·.comp g), by simp [h]⟩

/-- Eliminate one scalar by comparing each lower bound with each upper bound.
Inequalities whose functionals vanish on `a` stay unchanged. -/
lemma sweep {s : Set A} (h : PolyCone s) (a : A) :
    PolyCone {x | ∃ t : ℝ, x + t • a ∈ s} := by
  obtain ⟨F, h⟩ := h
  let Z := F.filter fun f => f a = 0
  let L := F.filter fun f => f a < 0
  let H := F.filter fun f => 0 < f a
  let bound (f : A →L[ℝ] ℝ) := (f a)⁻¹ • (-f)
  refine ⟨Z ∪ Finset.image₂ (fun f g => bound f - bound g) L H, fun x => ?_⟩
  rw [Finset.forall_mem_union, Finset.forall_mem_image₂]
  simp only [sub_apply, sub_nonpos]
  have lower (t : ℝ) (f : A →L[ℝ] ℝ) (e : f a < 0) :
      f (x + t • a) ≤ 0 ↔ bound f x ≤ t := by
    rw [map_add, map_smul, smul_eq_mul, ← le_neg_iff_add_nonpos_left]
    simp only [bound, smul_apply, neg_apply, smul_eq_mul, ← div_eq_inv_mul,
      div_le_iff_of_neg e]
  have upper (t : ℝ) (f : A →L[ℝ] ℝ) (e : 0 < f a) :
      f (x + t • a) ≤ 0 ↔ t ≤ bound f x := by
    rw [map_add, map_smul, smul_eq_mul, ← le_neg_iff_add_nonpos_left]
    simp only [bound, smul_apply, neg_apply, smul_eq_mul, ← div_eq_inv_mul,
      le_div_iff₀ e]
  constructor
  · rintro ⟨t, ht⟩
    rw [h] at ht
    constructor
    · intro f hf
      obtain ⟨m, e⟩ := Finset.mem_filter.mp hf
      simpa [e] using ht f m
    · intro f hf g hg
      obtain ⟨mf, ef⟩ := Finset.mem_filter.mp hf
      obtain ⟨mg, eg⟩ := Finset.mem_filter.mp hg
      exact ((lower t f ef).mp (ht f mf)).trans ((upper t g eg).mp (ht g mg))
  · rintro ⟨fixed, compatible⟩
    -- If L is empty, choose any t below all the upper bounds at x.
    -- Otherwise the largest lower bound works.
    obtain ⟨t, lo, hi⟩ : ∃ t, (∀ f ∈ L, bound f x ≤ t) ∧ ∀ g ∈ H, t ≤ bound g x := by
      rcases L.eq_empty_or_nonempty with empty | nonempty
      · obtain ⟨t, ht⟩ := (H.image fun g => bound g x).bddBelow
        exact ⟨t, by simp [empty], fun g hg => ht (Finset.mem_image_of_mem _ hg)⟩
      obtain ⟨f, hf, max⟩ := L.exists_max_image (fun f => bound f x) nonempty
      exact ⟨bound f x, max, compatible f hf⟩
    refine ⟨t, (h _).mpr fun f m => ?_⟩
    rcases lt_trichotomy (f a) 0 with e | e | e
    · exact (lower t f e).mpr (lo f (Finset.mem_filter.mpr ⟨m, e⟩))
    · simpa [e] using fixed f (Finset.mem_filter.mpr ⟨m, e⟩)
    · exact (upper t f e).mpr (hi f (Finset.mem_filter.mpr ⟨m, e⟩))

/-- Adjoining one generator to the subspace of allowed translations adds one sweep. -/
private lemma sweep_subspace {s : Set (A × B)} (h : PolyCone s)
    (V : Submodule ℝ B) (hV : V.FG) :
    PolyCone {p : A × B | ∃ y ∈ V, (p.1, p.2 + y) ∈ s} := by
  induction V, hV using Submodule.fg_sup_span_induction with
  | bot => simpa
  | sup V b _ ih =>
    rw [sup_comm]
    convert ih.sweep (0, b) using 1
    ext p
    simp [Submodule.exists_mem_sup, Submodule.mem_span_singleton, add_assoc]

lemma proj {s : Set (A × B)} (h : PolyCone s) [FiniteDimensional ℝ B] :
    PolyCone {x | ∃ y, (x,y) ∈ s} := by
  -- Allow every translation in B, then restrict to the slice (x, 0).
  simpa using (h.sweep_subspace ⊤ Module.Finite.fg_top).preimage
    (ContinuousLinearMap.inl ℝ A B)

open Wind

lemma sector {ι : Type} [Fintype ι] (k : Sector ι) : PolyCone k.cone :=
  ⟨k.faces, fun _ => Sector.cone_faces⟩

end PolyCone
end OAI.NumberTheory.EllipticRank.ANG
