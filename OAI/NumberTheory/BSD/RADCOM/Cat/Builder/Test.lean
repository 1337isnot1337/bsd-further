/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Graph
public import OAI.NumberTheory.BSD.RADCOM.Cat.Image

/-!
# Tests and covers

Test an arrow against a cut and a pair of wires: if we use inputs
from this cut, does its composition with the first wire agree with
the second wire? If the first wire covers the domain, this test
determines the arrow if it exists. Existence only needs a kernel
inclusion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

open Sheet Ob Arr
variable {C : Sheet} {f g a b : C.Arr} {U V : C.Cut} {X : C.Ob}

structure Test (f : C.Arr) (U : C.Cut) (a b : C.Arr) : Prop where
  mid : a.src = b.src
  src : a.tgt = f.src
  tgt : b.tgt = f.tgt
  full : U ≤ a.src.full
  eq (x) : x ∈ U → f (a x) = b x

structure Cover (f : C.Arr) (U : C.Cut) (a b : C.Arr) : Prop extends Test f U a b where
  surj : a.map U = f.src.full

theorem Test.graph (h : Test f U a b) : (a.pair b).map U ≤ f.graph := by
  rw [map_le_iff]
  intro x hx
  rw [pair_apply h.mid, h.src, h.tgt, ← h.eq x hx]
  exact mem_graph_apply ..

theorem Test.ker (h : Test f U a b) : U ⊓ a.ker ≤ b.ker := by
  intro x hx
  rw [mem_ker, ← h.mid, ← h.eq x hx.1, (mem_ker.mp hx.2).2, map_zero]
  exact ⟨h.full hx.1, rfl⟩

/-- On every subcut of U, the composite f ⊚ a and b have the same image. -/
theorem Test.map_eq (h : Test f U a b) (hv : V ≤ U) : f.map (a.map V) = b.map V := by
  rw [← map_comp]
  apply Cut.sg_injective
  apply SetLike.coe_injective
  change (f ⊚ a) '' (V.sg : Set C.El) = b '' (V.sg : Set C.El)
  exact Set.image_congr fun x hx => h.eq x (hv hx)

/-- On every subcut of U, restricting b to values in W restricts a to the preimage of W under f. -/
theorem Test.map_inf_comap (h : Test f U a b) (hv : V ≤ U) (W) :
    a.map (V ⊓ b.comap W) = a.map V ⊓ f.comap W := by
  rw [← Arr.map_inf_comap, ← comap_comp h.src]
  congr 1
  ext x
  rw [Cut.mem_inf, Cut.mem_inf, mem_comap, mem_comap, src_comp, h.mid]
  exact and_congr_right fun hx => by rw [comp_apply, h.eq x (hv hx)]

namespace Cover
variable (h : Cover f U a b)
include h

theorem lift {y} (hy : y ∈ f.src.full) : ∃ x ∈ U, a x = y := by rw [← h.surj] at hy; exact hy

theorem ext (p : f.Par g) (e : ∀ x ∈ U, g (a x) = b x) : f = g := by
  refine Arr.ext_mem p ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := h.lift hy
  exact (h.eq x hx).trans (e x hx).symm

theorem unique (t : Test g U a b) : f = g :=
  h.ext ⟨h.src.symm.trans t.src, h.tgt.symm.trans t.tgt⟩ t.eq

theorem map (hv : V ≤ f.src.full) : f.map V = b.map (U ⊓ a.comap V) := by
  rw [← h.map_eq inf_le_left, Arr.map_inf_comap, h.surj, inf_eq_right.mpr hv]

theorem comap (V) : f.comap V = a.map (U ⊓ b.comap V) := by
  rw [h.map_inf_comap le_rfl, h.surj, inf_eq_right.mpr (f.comap_le_full V)]

omit h
theorem graph (f : C.Arr) : Cover f f.graph (f.src.fst f.tgt) (f.src.snd f.tgt) where
  mid := rfl
  src := rfl
  tgt := rfl
  full := f.graph_le_full
  eq _ hx := (mem_graph.mp hx).2
  surj := f.isGraph.total

theorem self (f : C.Arr) : Cover f f.src.full f.src.id f where
  mid := rfl
  src := rfl
  tgt := rfl
  full := le_rfl
  eq _ _ := apply_id rfl _
  surj := im_id _

theorem exists_of_ker
    (mid : a.src = b.src) (hu : U ≤ a.src.full) (surj : a.map U = a.tgt.full)
    (ker : U ⊓ a.ker ≤ b.ker)
    : ∃ f, Cover f U a b := by
  have hg : a.tgt.IsGraph b.tgt ((a.pair b).map U) := by
    refine ⟨map_le_full .., ?_, le_bot_iff.mp ?_⟩
    · rw [← map_comp, fst_comp_pair rfl rfl, surj]
    · intro y hy
      obtain ⟨hy, x, hx, e⟩ := mem_comap.mp hy
      have ea : a x = 0 := by simpa using congrArg (a.tgt.fst b.tgt) e
      change y ∈ b.tgt.full at hy
      have eb : b x = y := by simpa [mid, id_apply hy] using congrArg (a.tgt.snd b.tgt) e
      exact eb ▸ (mem_ker.mp (ker ⟨hx, hu hx, ea⟩)).2
  obtain ⟨f, hf, he⟩ := hg.exists_arr
  refine ⟨f, ⟨mid, hf.src.symm, hf.tgt.symm, hu, ?_⟩, by rw [surj, hf.src]⟩
  intro x hx
  rw [← hf.zip_mem_graph (b.apply_mem x), he]
  exact ⟨x, hx, pair_apply mid x⟩

end Cover

end OAI.NumberTheory.BSD.RADCOM.Builder
