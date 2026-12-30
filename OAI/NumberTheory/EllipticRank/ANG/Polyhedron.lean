/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Apex.Wind.Faces

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

-- Fourier–Motzkin elimination keeps the lower and upper bounds in separate finite sets.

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

/-- A finite system of weak lower and upper bounds has a solution exactly when
each lower bound is at most each upper bound. -/
private lemma bounds_iff (L H : Finset ℝ) :
    (∃ t, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ H, t ≤ u) ↔ ∀ l ∈ L, ∀ u ∈ H, l ≤ u := by
  constructor
  · rintro ⟨t, lo, hi⟩ l hl u hu
    exact (lo l hl).trans (hi u hu)
  intro compatible
  -- Adjoin a common lower bound for H so the maximum exists even when L is empty.
  obtain ⟨b, hb⟩ := H.bddBelow
  refine ⟨(insert b L).max' (Finset.insert_nonempty _ _), ?_, ?_⟩
  · intro l hl
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem hl)
  · intro u hu
    rw [Finset.max'_le_iff, Finset.forall_mem_insert]
    exact ⟨hb hu, fun l hl => compatible l hl u hu⟩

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
  let value := fun f => bound f x
  have constraints (t : ℝ) : x + t • a ∈ s ↔
      (∀ f ∈ Z, f x ≤ 0) ∧ (∀ l ∈ L.image value, l ≤ t) ∧ ∀ u ∈ H.image value, t ≤ u := by
    rw [h]
    simp only [Z, L, H, Finset.forall_mem_image, Finset.mem_filter, and_imp, ← forall_and]
    refine forall_congr' fun f => forall_congr' fun _ => ?_
    simp only [map_add, map_smul, value, bound, smul_apply, neg_apply, smul_eq_mul,
      ← div_eq_inv_mul]
    rcases lt_trichotomy (f a) 0 with e | e | e
    · simp [e, e.ne, e.not_gt, div_le_iff_of_neg e, ← le_neg_iff_add_nonpos_left]
    · simp [e]
    · simp [e, e.ne', e.not_gt, le_div_iff₀ e, ← le_neg_iff_add_nonpos_left]
  simp only [mem_ofPred_eq, constraints, exists_and_left, bounds_iff]
  simp only [Finset.forall_mem_union, Finset.forall_mem_image₂, Finset.forall_mem_image,
    sub_apply, sub_nonpos, value]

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

/-- Add the linear image of a polyhedral cone by projecting out its parameter. -/
lemma add_image [FiniteDimensional ℝ B] {s : Set A} {t : Set B}
    (hs : PolyCone s) (ht : PolyCone t) (g : B →L[ℝ] A) :
    PolyCone {x | ∃ y ∈ t, x - g y ∈ s} := by
  let x := ContinuousLinearMap.fst ℝ A B
  let y := ContinuousLinearMap.snd ℝ A B
  exact ((ht.preimage y).inter (hs.preimage (x - g.comp y))).proj

open Wind

lemma sector {ι : Type} [Fintype ι] (k : Sector ι) : PolyCone k.cone :=
  ⟨k.faces, fun _ => Sector.cone_faces⟩

end PolyCone
end OAI.NumberTheory.EllipticRank.ANG
