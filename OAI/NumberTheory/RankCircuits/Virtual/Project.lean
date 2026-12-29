/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Spectrum.Arena

/-!
# Projections from additive support subspaces on regular cells
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma sides_disjoint (U : Set E) (x b) :
    Disjoint (U ∩ half x b) (U ∩ half (-x) (-b)) :=
  disjoint_left.mpr fun _ h g => (mem_half.mp h.2).not_ge (by
    have := mem_half.mp g.2
    rw [inner_neg_left,neg_lt_neg_iff] at this; exact this.le)

variable {A : Type*} [AddCommGroup A] [Module L A]

structure Grains (R : Set E → Submodule L A) : Prop where
  all (a) : a ∈ R univ
  hit_empty {a} (h : a ∈ R ∅) : a = 0
  mono : Monotone R
  split {U : Set E} {x b} (h : IsCut U x b) {a} (ha : a ∈ R U)
    : ∃ l ∈ R (U ∩ half x b), ∃ r ∈ R (U ∩ half (-x) (-b)), l + r = a
  disj
    {U : Set E} {x b} (h : IsCut U x b)
    {a} (hl : a ∈ R (U ∩ half x b)) (hr : a ∈ R (U ∩ half (-x) (-b)))
    : a = 0

namespace Grains

variable {R : Set E → Submodule L A} (G : Grains R) {U V : Set E} {x : E} {b : ℝ}

include G

/-- A linear map is determined on R(U) and on all R(V) disjoint from U. -/
lemma ext (p q : A →ₗ[L] A) (h : IsCell U)
    (inU : ∀ a ∈ R U, p a = q a)
    (outU : ∀ V, IsCell V → Disjoint V U → ∀ a ∈ R V, p a = q a) :
    ∀ a, p a = q a := by
  induction h with
  | univ => exact fun a => inU a (G.all a)
  | empty => exact fun a => outU _ .univ (by simp) a (G.all a)
  | @cut U h x b hx hb ih =>
    have hc : IsCut U x b := ⟨h,hx,hb⟩
    apply ih
    · intro a ha
      obtain ⟨l,hl,r,hr,rfl⟩ := G.split hc ha
      rw [map_add,map_add,inU l hl,
        outU _ hc.flip.left (sides_disjoint ..).symm r hr]
    · exact fun V hv hd => outU V hv (hd.mono_right inter_subset_left)

structure Projects (R : Set E → Submodule L A) (U : Set E) (p : A →ₗ[L] A) : Prop where
  fixes {a} (ha : a ∈ R U) : p a = a
  preserves {V : Set E} (h : IsCell V) {a} (ha : a ∈ R V) : p a ∈ R (V ∩ U)

lemma exists_projects (h : IsCell U) : ∃ p, Projects R U p := by
  induction h with
  | univ => exact ⟨LinearMap.id,fun _ => rfl,fun _ _ ha => by simpa using ha⟩
  | empty => exact ⟨0,fun ha => (G.hit_empty ha).symm, fun _ _ _ => Submodule.zero_mem _⟩
  | @cut U h x b hx hb ih =>
    obtain ⟨p,hp⟩ := ih

    have hc : IsCut U x b := ⟨h,hx,hb⟩
    -- Project along any complement containing the opposite side of the cut.
    have hd : Disjoint (R (U ∩ half x b)) (R (U ∩ half (-x) (-b))) :=
      Submodule.disjoint_def.mpr fun _ hl hr => G.disj hc hl hr
    obtain ⟨W, hW, hcomp⟩ := hd.symm.exists_isCompl
    let q := (R (U ∩ half x b)).projection W hcomp.symm
    refine ⟨q.comp p, ?_, ?_⟩
    · intro a ha
      rw [LinearMap.comp_apply, hp.fixes (G.mono inter_subset_left ha)]
      exact Submodule.projection_apply_of_mem_left _ ha
    · intro V hV a ha
      have hc' : IsCut (V ∩ U) x b := ⟨hV.inter h,hx,fun hz => hb hz.2⟩
      obtain ⟨y,hy,z,hz,eq⟩ := G.split hc' (hp.preserves hV ha)
      rw [inter_assoc] at hy hz
      rw [LinearMap.comp_apply, ← eq, map_add,
        show q y = y from Submodule.projection_apply_of_mem_left _ (G.mono inter_subset_right hy),
        show q z = 0 from Submodule.projection_apply_of_mem_right _ (hW (G.mono inter_subset_right hz)),
        add_zero]
      exact hy

def e (U : Set E) : A →ₗ[L] A := if h : IsCell U then (G.exists_projects h).choose else 0

lemma projects (h : IsCell U) : Projects R U (G.e U) := by
  rw [e,dite_eq_left h]
  exact (G.exists_projects h).choose_spec

lemma fixes (h : IsCell U) {a} (ha : a ∈ R U) : G.e U a = a :=
  (G.projects h).fixes ha

lemma supported (h : IsCell U) (a) : G.e U a ∈ R U := by
  simpa using (G.projects h).preserves .univ (G.all a)

lemma kills (h : IsCell U) (j : IsCell V) (d : Disjoint V U)
    {a} (ha : a ∈ R V) : G.e U a = 0 :=
  G.hit_empty (by simpa [d.inter_eq] using (G.projects h).preserves j ha)

lemma e_all (a) : G.e univ a = a := G.fixes .univ (G.all a)

lemma e_empty (a) : G.e ∅ a = 0 := G.hit_empty (G.supported .empty a)

lemma e_inter (h : IsCell U) (j : IsCell V) (a) :
    G.e U (G.e V a) = G.e (U ∩ V) a := by
  refine G.ext ((G.e U).comp (G.e V)) (G.e _) (h.inter j) ?_ ?_ a
  · intro c hc; rw [LinearMap.comp_apply,G.fixes j (G.mono inter_subset_right hc),
      G.fixes h (G.mono inter_subset_left hc),G.fixes (h.inter j) hc]
  · intro W w d c hc
    have d' : Disjoint (W ∩ V) U := disjoint_left.mpr fun _ g k => disjoint_left.mp d g.1 ⟨k,g.2⟩
    rw [LinearMap.comp_apply,G.kills h (w.inter j) d' ((G.projects j).preserves w hc),
      G.kills (h.inter j) w d hc]

lemma left (h : IsCut U x b) {l r a} (hl : l ∈ R (U ∩ half x b))
    (hr : r ∈ R (U ∩ half (-x) (-b))) (hadd : l+r = G.e U a) :
    G.e (U ∩ half x b) a = l := by
  have := congrArg (G.e (U ∩ half x b)) hadd.symm
  rwa [G.e_inter h.left h.cell, inter_eq_left.mpr inter_subset_left, map_add,
      G.fixes h.left hl,G.kills h.left h.flip.left (sides_disjoint ..).symm hr, add_zero] at this

lemma e_cut (h : IsCut U x b) (a) :
    G.e (U ∩ half x b) a + G.e (U ∩ half (-x) (-b)) a = G.e U a := by
  obtain ⟨l,hl,r,hr,eq⟩ := G.split h (G.supported h.cell a)
  rw [G.left h hl hr eq,G.left h.flip hr (by simpa using hl) ((add_comm r l).trans eq),eq]

lemma kills_away {a} (ha : ∀ V : Set E, 0 ∈ V → a ∈ R V)
    (h : IsCell U) (hne : 0 ∉ U) : G.e U a = 0 := by
  induction h with
  | univ => exact False.elim (hne trivial)
  | empty => exact G.e_empty a
  | @cut U h x b hx hb ih =>
    have hc : IsCut U x b := ⟨h,hx,hb⟩
    by_cases hz : 0 ∈ U
    · apply G.kills hc.left hc.flip.left (sides_disjoint ..).symm (ha _ ⟨hz,?_⟩)
      have hn : 0 ∉ half x b := fun g => hne ⟨hz,g⟩
      simp at hn ⊢
      exact hn.lt_of_ne (hb hz)
    · have := G.e_inter hc.left h a
      rwa [ih hz,map_zero, inter_eq_left.mpr inter_subset_left,eq_comm] at this

end Grains
end OAI.NumberTheory.RankCircuits.Virtual
