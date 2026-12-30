/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.ANG.Algebra

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

variable {m : ℕ} [NeZero m]
variable {k l j : Sector ι}
variable {x y z : E.Ω → ZMod m}

open Set

/-- Cellwise comparison. -/
def Facing (k l : Sector ι) : Prop := k ≤ l ∨ Disjoint (interior k.cone) l.cone

/-- If the interior of the first cone meets the second cone but the first
sector is not contained in the second, some face of the second cuts the first. -/
private lemma crossing_face (h : ¬ Facing k l) :
    ∃ f ∈ l.faces, ¬ k.carrier ⊆ side f ∧ ¬ k.carrier ⊆ side (-f) := by
  obtain ⟨outside, overlap⟩ := not_or.mp h
  obtain ⟨p, hp, mem⟩ := Set.not_disjoint_iff.mp overlap
  change ¬ (k : Set (Slope ι)) ⊆ (l : Set (Slope ι)) at outside
  obtain ⟨s, hs, out⟩ := Set.not_subset.mp outside
  replace out := mt Sector.mem_iff_faces.mpr out
  push Not at out
  obtain ⟨f, hf, violation⟩ := out
  refine ⟨f, hf, fun low => violation.not_ge (low hs), ?_⟩
  intro high
  have ne : f ≠ 0 := fun e => l.zero_notMem_faces (e ▸ hf)
  have pos := side_strict (neg_ne_zero.mpr ne) high hp
  rw [neg_apply, neg_lt_zero] at pos
  exact pos.not_ge (Sector.facets_le mem f hf)

/-- Sector induction principle. Prove a predicate additive modulo
transparency on cells refining the chosen sector family. -/
lemma Typed.refine (t : Typed k x)
    {I : Type} (l : I → Sector ι) (S : Finset I)
    (P : (E.Ω → ZMod m) → Prop)
    (add : ∀ x y z, Colorful x → Colorful y → Colorful z →
      Agree x (y+z) → P y → P z → P x)
    (cell : ∀ j ≤ k, (∀ i ∈ S, Facing j (l i)) → ∀ y, Typed j y → P y) : P x := by
  classical
  -- Count distinct faces that still cut the current sector.
  let cuts (j : Sector ι) := (S.biUnion fun i => (l i).faces).filter fun f =>
    ¬ j.carrier ⊆ side f ∧ ¬ j.carrier ⊆ side (-f)
  induction k using (measure fun j => (cuts j).card).wf.induction generalizing x with
  | h k ih =>
    by_cases resolved : ∀ i ∈ S, Facing k (l i)
    · exact cell k le_rfl resolved x t
    push Not at resolved
    obtain ⟨i, hi, unresolved⟩ := resolved
    obtain ⟨f, hf, low, high⟩ := crossing_face unresolved
    have active : f ∈ cuts k :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hf⟩, low, high⟩
    -- Both children lose f and neither gains a new cut.
    have step (j : Sector ι) (sub : j ≤ k) (removed : f ∉ cuts j)
        (y) (ty : Typed j y) : P y := by
      have fewer : cuts j ⊂ cuts k := by
        refine ⟨?_, fun rev => removed (rev active)⟩
        intro g hg
        obtain ⟨mem, a, b⟩ := Finset.mem_filter.mp hg
        have incl : j.carrier ⊆ k.carrier := sub
        exact Finset.mem_filter.mpr ⟨mem, mt incl.trans a, mt incl.trans b⟩
      exact ih j (Finset.card_lt_card fewer) ty fun u le => cell u (le.trans sub)
    cases slice k f with
    | all h => exact (low h).elim
    | none _ h => exact (high h).elim
    | split s =>
      apply add x _ _ t.color (s.left_typed t).color (s.right_typed t).color (s.agree t)
      · exact step s.l s.l_le (by simp [cuts, s.low]) _ (s.left_typed t)
      · exact step s.r s.r_le (by simp [cuts, s.high]) _ (s.right_typed t)

lemma slope_disjoint (d : Disjoint (interior k.cone) (interior l.cone)) :
    Disjoint (interior (k : Set (Slope ι))) (interior (l : Set (Slope ι))) :=
  Set.disjoint_left.mpr fun _ m n =>
    Set.disjoint_left.mp d ((Sector.dir_mem_interior_cone _).mpr m)
      ((Sector.dir_mem_interior_cone _).mpr n)

end OAI.NumberTheory.EllipticRank.ANG
