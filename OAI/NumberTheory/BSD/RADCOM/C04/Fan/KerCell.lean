/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.KerBoolean
public import Mathlib.Basic.Finite.Prod

/-!
# Cell decomposition of compatible partitions

Given finitely many compatible kernel partitions (kernels from each are
stable under each other partition), form joint kernels/cells by joining a
kernel from each partition. We recover a partition, with exact compatibility
for subfamilies (the cylinder rule).

To test an inclusion, split the stable cut along one axis at a time.
A piece supported on the labels g lies in the kernel of every other cell
by comparison at a coordinate where the labels differ. This gives the
splitting for a stable cut and, at the upper endpoint, the complement
law for the joint partition.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L G ι κ : Type*} [Lattice L] [Finite G]
variable {lo hi u v : L} {x : ι → G → L} {s t : Set ι} {i j : ι} {I J : Finset ι}

/-- Stability under a family. -/
structure FamKerStable (lo hi : L) (s : Set ι) (x : ι → G → L) (u : L) : Prop where
  mem : u ∈ Icc lo hi
  stable {i : ι} : i ∈ s → KerStable lo hi (x i) u

section Cell

variable {g : I → G}

omit [Finite G] in
@[simp]
theorem cellKer_le_iff : cellKer lo x I g ≤ u ↔ lo ≤ u ∧ ∀ i : I, x i (g i) ≤ u := by simp [cellKer]

variable (lo x I g)

omit [Finite G] in
@[simp]
theorem lo_le_cellKer : lo ≤ cellKer lo x I g := self_le_fjoin ..

omit [Finite G] in
theorem le_cellKer (i : I) : x i (g i) ≤ cellKer lo x I g := (cellKer_le_iff.mp le_rfl).2 i

omit [Finite G] in
theorem cellKer_congr {y : ι → G → L} (h : ∀ i ∈ I, ∀ g, x i g = y i g)
    : cellKer lo x I g = cellKer lo y I g :=
  fjoin_congr fun i _ => h i i.property _

end Cell

namespace FamKerStable

theorem sup (hu : FamKerStable lo hi s x u) (hv : FamKerStable lo hi s x v)
    : FamKerStable lo hi s x (u ⊔ v) := ⟨
  ⟨hu.mem.1.trans le_sup_left, sup_le hu.mem.2 hv.mem.2⟩,
  fun hi => (hu.stable hi).sup (hv.stable hi)
⟩

theorem fjoin
    (hu : FamKerStable lo hi s x u)
    {S : Finset κ} {f : κ → L} (hf : ∀ i ∈ S, FamKerStable lo hi s x (f i))
    : FamKerStable lo hi s x (fjoin u S f) :=
  fjoin_mem (fun _ _ => sup) hu hf

variable [IsModularLattice L]

theorem inf (hu : FamKerStable lo hi s x u) (hv : FamKerStable lo hi s x v)
    : FamKerStable lo hi s x (u ⊓ v) := ⟨
  ⟨le_inf hu.mem.1 hv.mem.1, inf_le_left.trans hu.mem.2⟩,
  fun hi => (hu.stable hi).inf (hv.stable hi)
⟩

theorem fmeet
    (hu : FamKerStable lo hi s x u)
    {S : Finset κ} {f : κ → L} (hf : ∀ i ∈ S, FamKerStable lo hi s x (f i))
    : FamKerStable lo hi s x (fmeet u S f) :=
  fmeet_mem (fun _ _ => inf) hu hf

theorem kerSet
    [Finite κ]
    (hu : FamKerStable lo hi s x u)
    {S : Set κ} {f : κ → L} (hf : ∀ i ∈ S, FamKerStable lo hi s x (f i))
    : FamKerStable lo hi s x (kerSet u f S) :=
  kerSet_mem (fun _ _ => inf) hu hf

end FamKerStable

namespace KernelPartFam

variable (h : KernelPartFam lo hi s x)
include h

theorem stable_lo : FamKerStable lo hi s x lo :=
  ⟨left_mem_Icc.mpr h.le, fun hi => (h.part hi).stable_lo⟩

theorem stable_hi : FamKerStable lo hi s x hi :=
  ⟨right_mem_Icc.mpr h.le, fun hi => (h.part hi).stable_hi⟩

variable [IsModularLattice L]

theorem famStable (hj : j ∈ s) (g) : FamKerStable lo hi s x (x j g) := by
  refine ⟨(h.part hj).mem g, fun {i} hi => ?_⟩
  obtain rfl | hne := eq_or_ne i j
  · exact (h.part hi).stable g
  · exact h.stable hi hj hne g

omit [IsModularLattice L] in
theorem subset (ht : t ⊆ s) : KernelPartFam lo hi t x :=
  ⟨h.le, fun hi => h.part (ht hi), fun hi hj => h.stable (ht hi) (ht hj)⟩

theorem stable_kerSet (hi' : i ∈ s) (t) : FamKerStable lo hi s x (kerSet hi (x i) t) :=
  h.stable_hi.kerSet fun g _ => h.famStable hi' g

theorem stable_cellKer (hI : ↑I ⊆ s) (g) : FamKerStable lo hi s x (cellKer lo x I g) :=
  h.stable_lo.fjoin fun i _ => h.famStable (hI i.property) _

theorem cellKer_lower (hu : FamKerStable lo hi s x u) (hI : ↑I ⊆ s) (g)
    : cellKer lo (fun i j => u ⊓ x i j) I g = u ⊓ cellKer lo x I g := by
  classical
  unfold cellKer
  generalize I.attach = S
  induction S using Finset.induction_on with
  | empty => rw [fjoin_empty, fjoin_empty, inf_eq_right.mpr hu.mem.1]
  | @insert i S _ ih =>
    have hi' := hI i.property
    have hv := h.stable_lo.fjoin (s := s) (S := S) fun j _ => h.famStable (hI j.property) (g j)
    rw [fjoin_insert, fjoin_insert, ih, sup_comm (x ..),
      ((hu.stable hi').splits (g i)).inf_sup_left ((hv.stable hi').splits _), sup_comm]

/-- It suffices to bound the stable pieces supported on one label per axis. -/
theorem le_of_axes (hu : FamKerStable lo hi s x u) (hv : lo ≤ v) (hI : ↑I ⊆ s)
    (bound : ∀ w ≤ u, FamKerStable lo hi s x w →
      (∀ i ∈ I, ∃ a, w ≤ kerAtom hi (x i) a) → w ≤ v) : u ≤ v := by
  classical
  induction I using Finset.induction_on generalizing u with
  | empty => exact bound u le_rfl hu (by simp)
  | @insert i I _ ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hI
    apply (h.part hI.1).le_of_atom (hu.stable hI.1) hv
    intro a
    have piece := hu.inf (h.stable_kerSet hI.1 {a}ᶜ)
    apply ih piece hI.2
    intro w hw hws labels
    apply bound w (hw.trans inf_le_left) hws
    rw [Finset.forall_mem_insert]
    exact ⟨⟨a, hw.trans inf_le_right⟩, labels⟩

variable (hI : ↑I ⊆ s)
include hI

theorem stable_cells (c) : FamKerStable lo hi s x (kerSet hi (cellKer lo x I) c) :=
  h.stable_hi.kerSet fun _ _ => h.stable_cellKer hI _

/-- To bound the meet of the kernels in c, bound the pieces supported outside c. -/
theorem cells_le (hv : lo ≤ v) {c : Set (I → G)}
    (outside : ∀ g ∉ c, ∀ w ≤ hi, (∀ i : I, w ≤ kerAtom hi (x i) (g i)) → w ≤ v) :
    kerSet hi (cellKer lo x I) c ≤ v := by
  apply h.le_of_axes (h.stable_cells hI c) hv hI
  intro w hw hws labels
  choose g hg using fun i : I => labels i i.property
  by_cases hc : g ∈ c
  · -- The piece lies in its own kernel, so each coordinate contributes only lo.
    have hk := hw.trans (kerSet_le _ _ hc)
    rw [← inf_eq_left.mpr hk, ← h.cellKer_lower hws hI]
    refine cellKer_le_iff.mpr ⟨hv, ?_⟩
    intro i
    have pair := (h.part (hI i.property)).pair (g i)
    exact (inf_le_inf (hg i) le_rfl).trans (pair.symm.inf.le.trans hv)
  · exact outside g hc w hws.mem.2 hg

/-- A cut lies in the joint summand exactly when it lies below hi and in
the chosen summand on each axis. -/
theorem le_kerAtom_cellKer_iff (g : I → G) :
    u ≤ kerAtom hi (cellKer lo x I) g ↔ u ≤ hi ∧ ∀ i : I, u ≤ kerAtom hi (x i) (g i) := by
  constructor
  · intro hu
    refine ⟨hu.trans (kerSet_le_hi ..), fun i => ?_⟩
    apply hu.trans
    apply h.cells_le hI ((h.part (hI i.property)).mem_kerSet _).1
    simp only [notMem_compl_iff, mem_singleton_iff]
    rintro _ rfl w _ hw
    exact hw i
  · rintro ⟨hu, axes⟩
    refine le_kerSet hu (fun y hy => ?_)
    obtain ⟨i, hne⟩ := Function.ne_iff.mp (show y ≠ g from hy)
    have hxy : u ≤ x i (y i) := (axes i).trans (kerSet_le _ _ hne)
    exact hxy.trans (le_cellKer _ _ _ _ i)

/-- A stable cut splits into the part in the cell kernel and the part in all other kernels. -/
theorem le_split_cell (hu : FamKerStable lo hi s x u) (g : I → G) :
    u ≤ u ⊓ cellKer lo x I g ⊔ u ⊓ kerAtom hi (cellKer lo x I) g := by
  apply h.le_of_axes hu ((le_inf hu.mem.1 (lo_le_cellKer ..)).trans le_sup_left) hI
  intro w hw hws labels
  choose z hz using fun i : I => labels i i.property
  have piece := (h.le_kerAtom_cellKer_iff hI z).mpr ⟨hws.mem.2, hz⟩
  obtain rfl | hne := eq_or_ne g z
  · exact (le_inf hw piece).trans le_sup_right
  · exact (le_inf hw (piece.trans (kerSet_le _ _ hne))).trans le_sup_left

/-- Joint partition. -/
theorem cell : KernelPart lo hi (cellKer lo x I) where
  le := h.le
  mem g := (h.stable_cellKer hI g).mem
  univ := le_antisymm (h.cells_le hI le_rfl (by simp)) (h.stable_cells hI _).mem.1
  sup g := le_antisymm (sup_le (h.stable_cellKer hI g).mem.2 (kerSet_le_hi ..))
    ((h.le_split_cell hI h.stable_hi g).trans (sup_le_sup inf_le_right inf_le_right))

theorem kerStable_cell (hu : FamKerStable lo hi s x u) : KerStable lo hi (cellKer lo x I) u :=
  ⟨hu.mem, fun g => ((h.cell hI).pair g).splits hu.mem (h.le_split_cell hI hu g)⟩

/-- Cylinder over a single coordinate. -/
theorem kerSet_eval_singleton (i : I) (a) : kerSet hi (cellKer lo x I) {g | g i = a} = x i a := by
  have hm := (h.part (hI i.property)).mem a
  refine le_antisymm (h.cells_le hI hm.1 ?_) (le_kerSet hm.2 (fun g hg => ?_))
  · intro g hg w _ hw
    have hne : a ≠ g i := Ne.symm hg
    exact (hw i).trans (kerSet_le _ _ hne)
  rw [← show g i = a from hg]
  exact le_cellKer ..

end KernelPartFam

end OAI.NumberTheory.BSD.RADCOM
