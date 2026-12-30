/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.Order.SupClosed
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Map
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Bounds
public import OAI.NumberTheory.HeckeWeil.AR.Rank

/-!
# Packaging a complete interval as a rank lattice

The inclusion (`val`) and clipping (`h.clip`) are scale maps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Set OAI.NumberTheory.HeckeWeil.AR

variable {α : Type*} [Lattice α] [SupSet α] [InfSet α] {a b : α} {r : α → ℝ}

/-- The interval with its rank metric determined by `h`. -/
def RankWindow (_h : IsRankOn a b r) := ↥(Icc a b)

variable {h : IsRankOn a b r}

namespace RankWindow

@[ext]
theorem ext {x y : RankWindow h} (he : x.val = y.val) : x = y := Subtype.ext he

section

local instance valLat : ValLat (RankWindow h) where
  toLattice := inferInstanceAs (Lattice (Icc a b))
  len x := r x.val - r a
  len_mono x y hxy := sub_le_sub (h.mono x.mem y.mem hxy) le_rfl
  len_val x y := by
    change (r (x.val ⊓ y.val) - r a) + (r (x.val ⊔ y.val) - r a) = (r x.val - r a) + (r y.val - r a)
    rw [sub_add_sub_comm, h.val x.mem y.mem, ← sub_add_sub_comm]

local instance bounded : BoundedOrder (RankWindow h) :=
  haveI : Fact (a ≤ b) := ⟨h.le⟩
  inferInstanceAs (BoundedOrder (Icc a b))

local instance metric : MetricSpace (RankWindow h) where
  dist x y := rankDist r x.val y.val
  dist_self _ := rankDist_self ..
  dist_comm _ _ := rankDist_comm ..
  dist_triangle x y z := h.dist_triangle x.mem y.mem z.mem
  eq_of_dist_eq_zero {x y} he := RankWindow.ext ((h.dist_eq_zero x.mem y.mem).mp he)

local instance complete : CompleteSpace (RankWindow h) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨x, hx, hlim⟩ := h.complete (fun i => (f i).mem) (Metric.cauchySeq_iff.mp hf)
  exact ⟨⟨x, hx⟩, tendsto_iff_dist_tendsto_zero.mpr hlim⟩

instance : RankLat (RankWindow h) :=
  RankLat.of _ (sub_self (r a)) fun x y => by
    rw [d1_eq_sub]
    exact (sub_sub_sub_cancel_right (r (x.val ⊔ y.val)) (r (x.val ⊓ y.val)) (r a)).symm

end

variable (x y : RankWindow h)

@[simp]
theorem val_inf : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp]
theorem val_sup : (x ⊔ y).val = x.val ⊔ y.val := rfl

theorem len_eq : len x = r x.val - r a := rfl

@[simp]
theorem dist_val : rankDist r x.val y.val = dist x y := rfl

end RankWindow

namespace IsRankOn
variable (h : IsRankOn a b r) {x y : α}

/-- Into the rank window. -/
def clip (x : α) : RankWindow h := ⟨(x ⊓ b) ⊔ a, le_sup_right, sup_le inf_le_right h.le⟩

theorem val_clip (hx : x ∈ Icc a b) : (h.clip x).val = x := by
  change (x ⊓ b) ⊔ a = x
  rw [inf_eq_left.mpr hx.2, sup_eq_left.mpr hx.1]

theorem len_clip (hx : x ∈ Icc a b) : len (h.clip x) = r x - r a := by
  rw [RankWindow.len_eq, h.val_clip hx]

theorem scale_clip : ScaleOn a b r ⊥ ⊤ len h.clip 1 where
  lo := RankWindow.ext (h.val_clip h.left)
  hi := RankWindow.ext (h.val_clip h.right)
  inf hx hy :=
    RankWindow.ext (by
      rw [RankWindow.val_inf, h.val_clip hx, h.val_clip hy, h.val_clip (inf_mem_Icc hx hy)])
  sup hx hy :=
    RankWindow.ext (by
      rw [RankWindow.val_sup, h.val_clip hx, h.val_clip hy, h.val_clip (sup_mem_Icc hx hy)])
  nonneg := zero_le_one
  scale hx := by rw [one_mul, OAI.NumberTheory.HeckeWeil.AR.len_bot, sub_zero, h.len_clip hx]

open Filter Topology

variable {ι : Type*}
include h

theorem tendsto_of_lub
    [Preorder ι]
    {f : ι → α} (hf : ∀ i, f i ∈ Icc a b)
    (hx : x ∈ Icc a b) (hm : Monotone f) (hl : IsLUB (range f) x)
    : Tendsto (fun i => rankDist r (f i) x) atTop (𝓝 0) := by
  let g (i : ι) : RankWindow h := ⟨f i, hf i⟩
  have mono : Monotone g := fun _ _ hij => hm hij
  have lub : IsLUB (range g) (⟨x, hx⟩ : RankWindow h) := by
    refine isLUB_iff_le_iff.mpr fun y => ?_
    simpa only [mem_upperBounds, forall_mem_range] using! (isLUB_le_iff (b := y.val) hl)
  exact tendsto_iff_dist_tendsto_zero.mp (tendsto_atTop_isLUB mono lub)

end IsRankOn

namespace ScaleOn
open Filter Topology

variable
  {β : Type*} [Lattice β] {c d : β} {s : β → ℝ} {f : α → β} {k : ℝ} (hf : ScaleOn a b r c d s f k)
include hf

omit [SupSet α] [InfSet α] in
theorem tendsto
    {ι : Type*} {l : Filter ι} {p : ι → α} {x : α} (hp : ∀ᶠ i in l, p i ∈ Icc a b)
    (hx : x ∈ Icc a b) (ht : Tendsto (fun i => rankDist r (p i) x) l (𝓝 0))
    : Tendsto (fun i => rankDist s (f (p i)) (f x)) l (𝓝 0) := by
  have h := ht.const_mul k
  rw [mul_zero] at h
  exact h.congr' (hp.mono (fun i hi => (hf.dist hi hx).symm))

theorem map_lub
    (hr : IsRankOn a b r) (hs : IsStrictOn c d s) {u : Set α} (hn : u.Nonempty) (hu : u ⊆ Icc a b)
    : IsLUB (f '' u) (f (sSup u)) := by
  have hmem := hr.sSup_mem hn hu
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact hf.mono (hu hx) hmem (hr.le_sSup hu hx)
  intro y hy
  -- The join closure is directed and has the same supremum as u.
  haveI : Nonempty (supClosure u) := (hn.mono subset_supClosure).to_subtype
  haveI : IsDirectedOrder (supClosure u) := supClosed_supClosure.directedOn.isDirectedOrder
  have bound : supClosure u ⊆ {x | x ∈ Icc a b ∧ f x ≤ y} := by
    refine supClosure_min ?_ ?_
    · exact fun _ hx => ⟨hu hx, hy (mem_image_of_mem f hx)⟩
    intro x hx z hz
    refine ⟨sup_mem_Icc hx.1 hz.1, ?_⟩
    rw [hf.sup hx.1 hz.1]
    exact sup_le hx.2 hz.2
  have hm (x : supClosure u) := (bound x.property).1
  have hl : IsLUB (range (Subtype.val : supClosure u → α)) (sSup u) := by
    rw [Subtype.range_coe, isLUB_supClosure]
    exact hr.lub hn hu
  have ht := hr.tendsto_of_lub hm hmem (Subtype.mono_coe _) hl
  have ht' := hf.tendsto (Eventually.of_forall hm) hmem ht
  exact hs.le_of_tendsto_of_le (hf.mem hmem) ht'
    (Eventually.of_forall fun x => ⟨hf.mem (hm x), (bound x.property).2⟩)

theorem map_glb
    (hr : IsRankOn a b r) (hs : IsStrictOn c d s) {u : Set α} (hn : u.Nonempty) (hu : u ⊆ Icc a b)
    : IsGLB (f '' u) (f (sInf u)) :=
  hf.dual.map_lub hr.dual hs.dual hn (fun _ hx => dual_mem_Icc (hu hx))

variable [SupSet β] [InfSet β] (hr : IsRankOn a b r) (hs : IsRankOn c d s)
include hr hs

theorem map_sInf {u : Set α} (hn : u.Nonempty) (hu : u ⊆ Icc a b) : f (sInf u) = sInf (f '' u) :=
  (hf.map_glb hr hs.toIsStrictOn hn hu).unique
    (hs.glb (hn.image _) (image_subset_iff.mpr (fun _ hx => hf.mem (hu hx))))

end ScaleOn
end OAI.NumberTheory.BSD.RADCOM
