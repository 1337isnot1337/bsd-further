/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel

/-!
# Graphs and binary relations

`Ob.exists_arr` is the key graph recognition lemma.
See also `Ob.IsGraph` in lattice terms.
`Arr.On.graph_projections` tests an arrow's image using its two projections.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C : Sheet} {X Y Z : C.Ob} {U V : C.Cut} {f g a b : C.Arr} {x y x' y' z : C.El}

/-- Checking inclusion of binary relations. -/
theorem Cut.le_of_zip (hu : U ≤ (X ⊞ Y).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U → X.zip Y x y ∈ V) : U ≤ V := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip (hu hz)
  exact h _ hx _ hy hz

theorem Cut.ext_zip (hu : U ≤ (X ⊞ Y).full) (hv : V ≤ (X ⊞ Y).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U ↔ X.zip Y x y ∈ V) : U = V :=
  le_antisymm (le_of_zip hu fun _ hx _ hy => (h _ hx _ hy).mp)
    (le_of_zip hv fun _ hx _ hy => (h _ hx _ hy).mpr)

namespace Arr

theorem mem_graph : z ∈ f.graph ↔ z ∈ (f.src ⊞ f.tgt).full ∧
    f (f.src.fst f.tgt z) = f.src.snd f.tgt z := by
  change (∃ x ∈ f.src.full, f.src.id.pair f x = z) ↔ _
  constructor
  · rintro ⟨x, _, rfl⟩
    simp [pair_apply]
  · rintro ⟨hz, he⟩
    refine ⟨_, fst_mem _ f.tgt z, ?_⟩
    rw [pair_apply, he, tgt_id, zip_id_left, unzip hz]
    rfl

theorem On.mem_graph (hf : f :ₒ X ⟶ Y) : z ∈ f.graph ↔ z ∈ (X ⊞ Y).full ∧
    f (X.fst Y z) = X.snd Y z := by rw [Arr.mem_graph, hf.src, hf.tgt]

theorem graph_le_full (f : C.Arr) : f.graph ≤ (f.src ⊞ f.tgt).full :=
  fun _ hz => (mem_graph.mp hz).1

theorem On.graph_le_full (hf : f :ₒ X ⟶ Y) : f.graph ≤ (X ⊞ Y).full := by
  rw [← hf.src, ← hf.tgt]
  exact f.graph_le_full

theorem On.zip_mem_graph (hf : f :ₒ X ⟶ Y) (hy : y ∈ Y.full) :
    X.zip Y x y ∈ f.graph ↔ f x = y := by
  rw [hf.mem_graph, and_iff_right (zip_mem ..), fst_zip, snd_zip, apply_id hf.src,
    id_apply hy]

theorem zip_mem_graph (hy : y ∈ f.tgt.full) :
    f.src.zip f.tgt x y ∈ f.graph ↔ f x = y := f.on_self.zip_mem_graph hy

theorem On.mem_graph_apply (hf : f :ₒ X ⟶ Y) (x : C.El) : X.zip Y x (f x) ∈ f.graph :=
  (hf.zip_mem_graph (hf.apply_mem _)).mpr rfl

@[simp] theorem mem_graph_apply (f : C.Arr) (x : C.El) :
    f.src.zip f.tgt x (f x) ∈ f.graph := f.on_self.mem_graph_apply x

theorem graph_le_iff (h : f.Par g) : f.graph ≤ g.graph ↔ f = g := by
  constructor
  · intro hle
    exact ext h.src h.tgt fun x =>
      ((zip_mem_graph (On.apply_mem h x)).mp (hle (On.mem_graph_apply h x))).symm
  · rintro rfl; exact le_rfl

theorem graph_inj (h : f.Par g) : f.graph = g.graph ↔ f = g :=
  ⟨fun he => (graph_le_iff h).mp he.le, congrArg _⟩

end Arr
namespace Ob

/-- Functional relation gives an arrow, by graph admissibility. -/
theorem exists_arr (X Y : C.Ob) (hu : U ≤ (X ⊞ Y).full)
    (hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U) :
    ∃ f, (f :ₒ X ⟶ Y) ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    simpa only [zip_id_left] using hg _ (X.id_mem x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem _) (by simp)
    map_add' := fun x x' => uniq (Cut.add_mem _ (mem x) (mem x')) (by
      rw [zip_add]
      exact U.add_mem (zipval x) (zipval x'))
  }

  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro x
      exact uniq (x := X.id x) (mem x) (by rw [zip_id_left]; exact zipval x)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ x ∈ X.full, X.zip Y x (val x) = z) ↔ z ∈ U
        constructor
        · rintro ⟨x, _, rfl⟩
          exact zipval x
        · intro hz
          obtain ⟨x, hx, y, hy, rfl⟩ := exists_zip (hu hz)
          exact ⟨x, hx, by rw [uniq hy hz]⟩
      rw [e]
      exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : f :ₒ X ⟶ Y := ⟨rfl, rfl⟩
  refine ⟨f, hf, Cut.ext_zip hf.graph_le_full hu ?_⟩
  intro x _ y hy
  rw [hf.zip_mem_graph hy]
  exact ⟨fun e => e ▸ zipval x, uniq hy⟩

/-- Lattice characterization. A graph projects onto X, with zero fiber a singleton. -/
structure IsGraph (X Y : C.Ob) (U : C.Cut) : Prop where
  le_full : U ≤ (X ⊞ Y).full
  total : (X.fst Y).map U = X.full
  single : (X.inr Y).comap U = ⊥

theorem IsGraph.exists_unique (h : X.IsGraph Y U) (hx : x ∈ X.full) :
    ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
  have : x ∈ (X.fst Y).map U := h.total.symm ▸ hx
  obtain ⟨z, hz, rfl⟩ := this
  have hzip : X.zip Y (X.fst Y z) (X.snd Y z) ∈ U := by
    rw [unzip (h.le_full hz)]
    exact hz
  refine ⟨_, ⟨snd_mem X Y z, hzip⟩, ?_⟩
  rintro y ⟨hy, hzip'⟩
  have hsub := U.sub_mem hzip' hzip
  rw [← zip_sub, sub_self, zip_zero_left] at hsub
  have : y - X.snd Y z ∈ (X.inr Y).comap U :=
    ⟨Cut.sub_mem Y.full hy (snd_mem X Y z), hsub⟩
  rwa [h.single, Cut.mem_bot, sub_eq_zero] at this

theorem IsGraph.exists_arr (h : X.IsGraph Y U) : ∃ f, (f :ₒ X ⟶ Y) ∧ f.graph = U :=
  Ob.exists_arr X Y h.le_full fun _ hx => h.exists_unique hx

end Ob
namespace Arr

theorem On.isGraph (hf : f :ₒ X ⟶ Y) : X.IsGraph Y f.graph := by
  refine ⟨hf.graph_le_full, le_antisymm ?_ ?_, le_bot_iff.mp ?_⟩
  · rintro _ ⟨z, _, rfl⟩
    exact fst_mem X Y z
  · intro x hx
    exact ⟨_, hf.mem_graph_apply x, by rw [fst_zip, id_apply hx]⟩
  · intro y hy
    have hz : X.inr Y y ∈ f.graph := hy.2
    rw [← zip_zero_left, hf.zip_mem_graph hy.1, map_zero] at hz
    exact hz.symm

theorem isGraph (f : C.Arr) : f.src.IsGraph f.tgt f.graph := f.on_self.isGraph

/-! ## Projecting an arrow whose image lies in a graph -/

variable {i : C.Arr}

/-- Only the image of `i` needs to lie in the biproduct. -/
theorem On.im_le_graph_iff (hf : f :ₒ X ⟶ Y) (hi : i.im ≤ (X ⊞ Y).full) :
    i.im ≤ f.graph ↔ f ⊚ (X.fst Y ⊚ i) = X.snd Y ⊚ i := by
  constructor
  · intro h
    exact Arr.ext rfl hf.tgt fun x => (hf.mem_graph.mp (h (i.apply_mem_im x))).2
  · intro comm z hz
    refine hf.mem_graph.mpr ⟨hi hz, ?_⟩
    obtain ⟨x, _, rfl⟩ := mem_im.mp hz
    exact congr_apply comm x

/-- The first coordinate determines a point of the graph. -/
theorem On.fst_inj_on_graph (hf : f :ₒ X ⟶ Y) (hx : x ∈ f.graph) (hy : y ∈ f.graph)
    (h : X.fst Y x = X.fst Y y) : x = y := by
  obtain ⟨hx, ex⟩ := hf.mem_graph.mp hx
  obtain ⟨hy, ey⟩ := hf.mem_graph.mp hy
  apply plus_ext hx hy h
  rw [← ex, ← ey, h]

theorem On.ker_fst_comp_of_le_graph (hf : f :ₒ X ⟶ Y) (h : i.im ≤ f.graph) :
    (X.fst Y ⊚ i).ker = i.ker := by
  refine le_antisymm ?_ (ker_le_ker_comp ..)
  intro x hx
  obtain ⟨hx, e⟩ := mem_ker.mp hx
  refine mem_ker.mpr ⟨hx, hf.fst_inj_on_graph (h (i.apply_mem_im x)) (Cut.zero_mem _) ?_⟩
  rw [map_zero]
  exact e

/-- Under graph inclusion, surjectivity onto the first coordinate gives the whole graph. -/
theorem On.im_eq_graph_iff_epi (hf : f :ₒ X ⟶ Y) (h : i.im ≤ f.graph) :
    i.im = f.graph ↔ (X.fst Y ⊚ i).Epi := by
  constructor
  · intro e
    change (X.fst Y ⊚ i).im = X.full
    rw [im_comp, e, hf.isGraph.total]
  · intro epi
    refine le_antisymm h ?_
    intro z hz
    obtain ⟨x, hx, e⟩ := epi.surj (fst_mem X Y z)
    exact mem_im.mpr ⟨x, hx, hf.fst_inj_on_graph (h (i.apply_mem_im x)) hz e⟩

/-- Graph inclusion says that the two projections commute with `f`. Under inclusion,
the first projection preserves the kernel and detects equality with the graph. -/
theorem On.graph_projections (hf : f :ₒ X ⟶ Y) (hi : i.im ≤ (X ⊞ Y).full) :
    let p := X.fst Y ⊚ i
    let q := X.snd Y ⊚ i
    (i.im ≤ f.graph ↔ f ⊚ p = q) ∧
      (i.im ≤ f.graph → p.ker = i.ker ∧ (i.im = f.graph ↔ p.Epi)) :=
  ⟨hf.im_le_graph_iff hi, fun h => ⟨hf.ker_fst_comp_of_le_graph h, hf.im_eq_graph_iff_epi h⟩⟩

/-- A mono with image the graph presents the source of `f` via the first projection. -/
theorem On.iso_fst_of_im_eq_graph (hf : f :ₒ X ⟶ Y) (m : i.Mono) (e : i.im = f.graph) :
    (X.fst Y ⊚ i).Iso ∧ f ⊚ (X.fst Y ⊚ i) = X.snd Y ⊚ i := by
  obtain ⟨comm, proj⟩ := hf.graph_projections (e.le.trans hf.graph_le_full)
  obtain ⟨ker, epi⟩ := proj e.le
  exact ⟨⟨ker.trans m, epi.mp e⟩, comm.mp e.le⟩

/-- For a pair the projections recover the original arrows. -/
theorem On.pair_graph_projections (hf : f :ₒ X ⟶ Y) (ha : a :ₒ Z ⟶ X) (hb : b :ₒ Z ⟶ Y) :
    ((a.pair b).im ≤ f.graph ↔ f ⊚ a = b) ∧
      ((a.pair b).im ≤ f.graph → a.ker = (a.pair b).ker ∧ ((a.pair b).im = f.graph ↔ a.Epi)) := by
  have hi : (a.pair b).im ≤ (X ⊞ Y).full := by
    rw [← (ha.pair hb).tgt]
    exact im_le_full _
  simpa only [fst_comp_pair ha.tgt hb.tgt, snd_comp_pair ha.tgt hb.tgt (ha.src.trans hb.src.symm)]
    using hf.graph_projections hi

/-- Transporting the graph across a square gives the image of its two paths from the source. -/
theorem map_graph_eq_pair (ha : a.src = f.src) (hb : b.src = f.tgt) :
    (a ⊞ b).map f.graph = (a.pair (b ⊚ f)).im := by
  rw [graph, ← im_comp, plus_pair (a := f.src.id) ha.symm hb.symm, comp_id ha]

end Arr

theorem Ob.isGraph_iff : X.IsGraph Y U ↔ ∃ f, (f :ₒ X ⟶ Y) ∧ f.graph = U := by
  refine ⟨IsGraph.exists_arr, ?_⟩
  rintro ⟨f, hf, rfl⟩
  exact hf.isGraph

namespace Ob

open scoped Classical in
/-- Arrow determined by U interpreted as graph, or zero on failure. -/
def ofGraph (X Y : C.Ob) (U : C.Cut) : C.Arr :=
  if h : X.IsGraph Y U then h.exists_arr.choose else X.zero Y

theorem on_ofGraph (X Y : C.Ob) (U : C.Cut) : X.ofGraph Y U :ₒ X ⟶ Y := by
  unfold ofGraph
  split
  · rename_i h; exact h.exists_arr.choose_spec.1
  · exact ⟨rfl, rfl⟩

@[simp] theorem src_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).src = X :=
  (on_ofGraph ..).src

@[simp] theorem tgt_ofGraph (X Y : C.Ob) (U : C.Cut) : (X.ofGraph Y U).tgt = Y :=
  (on_ofGraph ..).tgt

theorem graph_ofGraph (h : X.IsGraph Y U) : (X.ofGraph Y U).graph = U := by
  rw [ofGraph, dite_eq_left h]
  exact h.exists_arr.choose_spec.2

end Ob
end OAI.NumberTheory.BSD.RADCOM.Sheet
