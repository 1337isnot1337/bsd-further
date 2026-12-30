/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open Filter Topology
open scoped Classical

lemma eventually_all_cofinite
    {X I : Type*} {l : Filter X} {P : X → I → Prop}
    (h : ∀ i, ∀ᶠ x in l, P x i)
    (he : ∀ᶠ xi in l ×ˢ cofinite, P xi.1 xi.2) : ∀ᶠ x in l, ∀ i, P x i := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp he
  filter_upwards [hs, (eventually_all_finite (show tᶜ.Finite from ht)).mpr (fun i _ => h i)]
    with x hx hx' i
  by_cases hi : i ∈ t
  · exact hst (a:=(x,i)) ⟨hx,hi⟩
  exact hx' i hi

/-- A cofinite property holds outside every sufficiently large finite set. -/
lemma eventually_outside {I : Type*} {P : I → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ s : Finset I in atTop, ∀ i ∉ s, P i := by
  filter_upwards [eventually_ge_atTop (eventually_cofinite.mp h).toFinset] with s hs i hi
  by_contra e
  exact hi (hs (by simpa))

variable {I X : Type} [TopologicalSpace X] {Y : I → Type} [∀ i, TopologicalSpace (Y i)]

/-- `r` presents `X` as the restricted product of the `Y i` along the sets `C i`: a map converges
exactly when its coordinates do and they are eventually in `C i` for almost all `i`. -/
structure Rip (r : ∀ i, X → Y i) (C : ∀ i, Set (Y i)) : Prop where
  tendsto {α : Type} {l : Filter α} {f : α → X} {x : X} :
    Tendsto f l (𝓝 x)
      ↔ (∀ i, Tendsto (fun a => r i (f a)) l (𝓝 (r i x)))
        ∧ ∀ᶠ ai : α × I in l ×ˢ cofinite, r ai.2 (f ai.1) ∈ C ai.2

namespace Rip

variable {r : ∀ i, X → Y i} {C : ∀ i, Set (Y i)} (h : Rip r C)
include h

lemma compact_late {s : Set X} (hs : IsCompact s) :
    ∀ᶠ i in cofinite, ∀ x ∈ s, r i x ∈ C i := by
  have hp : ∀ᶠ xi in 𝓝ˢ s ×ˢ cofinite, r xi.2 xi.1 ∈ C xi.2 :=
    hs.mem_nhdsSet_prod_of_forall (fun x _ => (h.tendsto.mp (tendsto_id (x:=𝓝 x))).2)
  obtain ⟨u,hu,t,ht,hut⟩ := mem_prod_iff.mp hp
  exact mem_of_superset ht fun i hi x hx => hut (a:=(x,i)) ⟨subset_of_mem_nhdsSet hu hx,hi⟩

lemma late (x : X) : ∀ᶠ i in cofinite, r i x ∈ C i := by
  simpa using h.compact_late (isCompact_singleton (x:=x))

lemma box_mem {s : ∀ i, Set (Y i)} {x : X} (hs : ∀ i, s i ∈ 𝓝 (r i x))
    (he : ∀ᶠ i in cofinite, C i ⊆ s i) : {x | ∀ i, r i x ∈ s i} ∈ 𝓝 x := by
  obtain ⟨ht,hf⟩ := h.tendsto.mp (tendsto_id (x:=𝓝 x))
  exact eventually_all_cofinite (l:=𝓝 x) (P:=fun x i => r i x ∈ s i)
    (fun i => ht i (hs i))
    ((hf.and (tendsto_snd.eventually he)).mono fun _ h => h.2 h.1)

lemma continuous_of_late {α : Type} [TopologicalSpace α] {f : α → X}
    (hf : ∀ i, Continuous fun x => r i (f x)) (he : ∀ᶠ i in cofinite, ∀ x, r i (f x) ∈ C i) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x => h.tendsto.mpr
    ⟨fun i => (hf i).tendsto x, (tendsto_snd.eventually he).mono fun _ hi => hi _⟩

/-- A box is compact when its factors are and every family that is eventually in `C`
comes from exactly one point. -/
lemma isCompact_box (fill : ∀ x : ∀ i, Y i, (∀ᶠ i in cofinite, x i ∈ C i) → ∃ y, ∀ i, r i y = x i)
    (ext : ∀ {x y}, (∀ i, r i x = r i y) → x = y) {s : ∀ i, Set (Y i)}
    (hs : ∀ i, IsCompact (s i)) (he : ∀ᶠ i in cofinite, ∀ x ∈ s i, x ∈ C i) :
    IsCompact {x | ∀ i, r i x ∈ s i} := by
  have hc (i) : CompactSpace (s i) := isCompact_iff_compactSpace.mp (hs i)
  choose f hf using fun x : ∀ i, s i =>
    fill (fun i => x i) (he.mono fun i h => h _ (x i).property)
  have hh : Continuous f := h.continuous_of_late
    (fun i => by simp only [hf]; fun_prop)
    (he.mono fun i h x => by rw [hf]; exact h _ (x i).property)
  convert! isCompact_range hh
  ext x
  exact ⟨fun h => ⟨fun i => ⟨_, h i⟩, ext (hf _)⟩,
    by rintro ⟨z,rfl⟩ i; rw [hf]; exact (z i).property⟩

lemma refine_box {x : X} (hc : ∀ᶠ i in cofinite, IsOpen (C i)) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ u : ∀ i, Set (Y i),
      (∀ i, IsOpen (u i)) ∧ (∀ i, r i x ∈ u i) ∧
      (∀ᶠ i in cofinite, u i = C i) ∧ {x | ∀ i, r i x ∈ u i} ⊆ s := by
  let D := {i | IsOpen (C i) ∧ r i x ∈ C i}
  have hd : D ∈ cofinite := hc.and (h.late x)
  let t := {y : X | ∀ i ∈ D, r i y ∈ C i}
  let f (x : X) := fun i => r i x
  have hl : comap f (𝓝 (f x)) ⊓ 𝓟 t ≤ 𝓝 x := by
    rw [← tendsto_id']
    exact h.tendsto.mpr ⟨tendsto_pi_nhds.mp (tendsto_comap.mono_left inf_le_left),
      mem_prod_iff.mpr ⟨t, mem_inf_of_right (mem_principal_self _), D, hd, fun _ hi => hi.1 _ hi.2⟩⟩
  obtain ⟨u,hu,hus⟩ := mem_comap.mp (mem_inf_principal.mp (hl hs))
  rw [nhds_pi, mem_pi] at hu
  obtain ⟨J,hj,a,ha,hau⟩ := hu
  refine ⟨fun i => (if i ∈ J then interior (a i) else Set.univ) ∩
    (if i ∈ D then C i else Set.univ), ?_, ?_, ?_, ?_⟩
  · intro i
    apply IsOpen.inter
    · split; exact isOpen_interior; exact isOpen_univ
    · split; rename_i hi; exact hi.1
      exact isOpen_univ
  · intro i
    constructor
    · split; exact mem_interior_iff_mem_nhds.mpr (ha i); trivial
    · split; rename_i hi; exact hi.2
      trivial
  · filter_upwards [show Jᶜ ∈ cofinite by simpa, hd] with i hi hi'
    rw [ite_eq_right hi, ite_eq_left hi', Set.univ_inter]
  · intro y hy
    apply hus
    · apply hau
      intro i hi
      exact interior_subset (by simpa only [ite_eq_left hi] using (hy i).1)
    · exact fun i hi => by simpa only [ite_eq_left hi] using (hy i).2

end Rip

end OAI.NumberTheory.RankCircuits.LT
