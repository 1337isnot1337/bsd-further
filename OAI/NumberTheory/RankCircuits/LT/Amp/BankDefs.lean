/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Base.Rip

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

/-- Data presenting G as a restricted product of the X i. -/
structure Bank
    (G : Type) [Group G] [TopologicalSpace G]
    {ι : Type} (X : ι → Type) [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)] where
  get (i : ι) : G →* X i
  std (i : ι) : Subgroup (X i)
  send (i : ι) : X i →* G
  compact_std (i) : IsCompact (std i : Set (X i))
  open_std : ∀ᶠ i in cofinite, IsOpen (std i : Set (X i))
  get_send (i) (x) : get i (send i x) = x
  get_send_of_ne {i j} (h : i ≠ j) (x) : get i (send j x) = 1
  ext {g h} : (∀ i, get i g = get i h) → g = h
  fill (x : ∀ i, X i) : (∀ᶠ i in cofinite, x i ∈ std i) → ∃ g, ∀ i, get i g = x i
  tendsto {α : Type} {l : Filter α} {f : α → G} {g : G}
    : Tendsto f l (𝓝 g)
      ↔ (∀ i, Tendsto (fun a => get i (f a)) l (𝓝 (get i g)))
        ∧ ∀ᶠ p in l ×ˢ cofinite, get p.2 (f p.1) ∈ std p.2

namespace Bank
variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

attribute [simp] get_send

@[fun_prop] lemma continuous_get (i) : Continuous (b.get i) :=
  continuous_iff_continuousAt.mpr fun _ => (b.tendsto.mp tendsto_id).1 i

lemma rip : Rip (fun i g => b.get i g) (fun i => (b.std i : Set (X i))) := ⟨b.tendsto⟩

lemma compact_late {S : Set G} (h : IsCompact S) :
    ∀ᶠ i in cofinite, ∀ g ∈ S, b.get i g ∈ b.std i :=
  b.rip.compact_late h

lemma late (g : G) : ∀ᶠ i in cofinite, b.get i g ∈ b.std i :=
  b.rip.late g

@[fun_prop] lemma continuous_send (i) : Continuous (b.send i) := by
  refine b.rip.continuous_of_late (fun j => ?_)
    ((eventually_cofinite_ne i).mono fun j h => by simp [b.get_send_of_ne h])
  by_cases h : j = i
  · subst j; simp only [get_send]; exact continuous_id
  simpa only [b.get_send_of_ne h] using continuous_const

/-- Product box. -/
def box (W : ∀ i, Set (X i)) : Set G := {g | ∀ i, b.get i g ∈ W i}

lemma mem_box {W : ∀ i, Set (X i)} {g : G} : g ∈ b.box W ↔ ∀ i, b.get i g ∈ W i := .rfl

lemma compact_box {W : ∀ i, Set (X i)} (h : ∀ i, IsCompact (W i))
    (e : ∀ᶠ i in cofinite, ∀ x ∈ W i, x ∈ b.std i) : IsCompact (b.box W) :=
  b.rip.isCompact_box b.fill b.ext h e

lemma open_box {W : ∀ i, Set (X i)}
    (h : ∀ i, IsOpen (W i))
    (e : ∀ᶠ i in cofinite, ∀ x ∈ b.std i, x ∈ W i) :
    IsOpen (b.box W) :=
  isOpen_iff_mem_nhds.mpr fun _ hg => b.rip.box_mem (fun i => (h i).mem_nhds (hg i)) e

end Bank
end OAI.NumberTheory.RankCircuits.LT
