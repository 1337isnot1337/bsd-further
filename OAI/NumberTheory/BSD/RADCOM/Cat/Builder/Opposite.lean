/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Simulation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedPullback
public import OAI.NumberTheory.BSD.RADCOM.Cat.Graph
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
public import OAI.NumberTheory.BSD.RADCOM.Cat.Image
public import Mathlib.Order.Interval.Set.Basic

/-!
Opposite sheet construction

Reverse arrows; dualize the cell cut lattices and exchange images and
preimages. The modular law gives kernel excision and hence weak pullbacks.
Barr representation thus yields an opposite sheet. Surjectivity
on arrows is verified by graphs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

namespace Opposite
open Sheet Ob Arr

variable {C D : Sheet} {A B : C.Ob}

abbrev Hom (A B : C.Ob) := B.Hom A

abbrev L (A : C.Ob) := (Set.Iic A.full)ᵒᵈ

def P (C : Sheet) : Preadd C.Ob Hom where
  id _ := 1
  comp g f := f.comp g
  plus := (· ⊞ ·)
  inl A B := ⟨A.fst B, ⟨rfl,rfl⟩⟩
  inr A B := ⟨A.snd B, ⟨rfl,rfl⟩⟩
  fst A B := ⟨A.inl B, ⟨rfl,rfl⟩⟩
  snd A B := ⟨A.inr B, ⟨rfl,rfl⟩⟩
  id_comp := Ob.Hom.comp_one
  comp_id := Ob.Hom.one_comp
  comp_assoc _ _ _ := rfl
  comp_add _ _ _ := Ob.Hom.add_comp ..
  add_comp _ _ _ := Ob.Hom.comp_add ..
  fst_inl _ _ := Ob.Hom.ext (fst_inl ..)
  fst_inr _ _ := Ob.Hom.ext (snd_inl ..)
  snd_inl _ _ := Ob.Hom.ext (fst_inr ..)
  snd_inr _ _ := Ob.Hom.ext (snd_inr ..)
  biprod _ _ := Ob.Hom.ext (inl_fst_add_inr_snd ..)


theorem full_le (u : L A) : u.1 ≤ A.full := u.2

def seed (C : Sheet) : Seed (P C) L where
  map f u := ⟨f.arr.comap u.1, (f.arr.comap_le_full _).trans (congrArg Ob.full f.on.src).le⟩
  comap f v := ⟨f.arr.map v.1, (f.arr.map_le_full _).trans (congrArg Ob.full f.on.tgt).le⟩
  gc f u v := (map_le_iff_le_comap (f.on.src.symm ▸ full_le v)).symm
  map_id u := Subtype.ext ((comap_id ..).trans (inf_eq_left.mpr (full_le u)))
  map_comp f g u := Subtype.ext (comap_comp (f.on.tgt.trans g.on.src.symm) _)
  map_zero _ _ _ := Subtype.ext (comap_zero_arr ..)
  map_sub f g u := by
    change f.arr.comap u.1 ⊓ g.arr.comap u.1 ≤ (f.arr - g.arr).comap u.1
    intro x hx
    rw [mem_comap]
    refine ⟨hx.1.1, ?_⟩
    rw [sub_apply (f.par g)]
    exact u.1.sub_mem hx.1.2 hx.2.2

/-- Adding V leaves the preimage of U unchanged exactly when the two
enlargements of U by the image and by V intersect in U. -/
theorem comap_sup_eq_iff (f : C.Arr) (U V : C.Cut) :
    f.comap (U ⊔ V) = f.comap U ↔ (U ⊔ f.im) ⊓ (U ⊔ V) = U := by
  rw [sup_inf_assoc_of_le _ le_sup_left, ← map_comap, sup_eq_left,
    map_le_iff_le_comap (comap_le_full ..)]
  exact ⟨Eq.le, fun h => le_antisymm h (f.comap_mono le_sup_left)⟩

theorem weakPB (C : Sheet) : (seed C).WeakPB := by
  apply Seed.Excision.weakPB
  intro X Y Z f g u h
  -- In the opposite seed, excision is symmetric in the two images modulo u.
  have hf : f.arr.comap (u.1 ⊔ g.arr.map Z.full) = f.arr.comap u.1 :=
    congrArg (fun v => v.1) h
  apply Subtype.ext
  change g.arr.comap (u.1 ⊔ f.arr.map Y.full) = g.arr.comap u.1
  rw [map_full g.on.src, comap_sup_eq_iff] at hf
  rw [map_full f.on.src, comap_sup_eq_iff, inf_comm]
  exact hf

/-- A signed, transposed graph is the kernel of the copair
of identity and the function. -/
def cos (A : C.Ob) (f : C.Arr) : C.Cut := (A.id.copair f).ker

section
variable {f : C.Arr} (hf : f :ₒ B ⟶ A)
include hf

theorem cos_le : cos A f ≤ (A ⊞ B).full :=
  (ker_le_full _).trans (by simp [hf.src])

theorem mem_cos {x y : C.El} (hx : x ∈ A.full) :
    A.zip B x y ∈ cos A f ↔ x + f y = 0 := by
  simp [cos, mem_ker, hf.src, hf.tgt, id_apply hx]

theorem comap_cos : (A.inl B).comap (cos A f) = ⊥ := by
  refine le_bot_iff.mp ?_
  intro x hx
  have : A.zip B x 0 ∈ cos A f := by rw [zip_zero_right]; exact hx.2
  simpa using (mem_cos hf hx.1).mp this

theorem cos_graph (y : C.El) : A.zip B (-f y) y ∈ cos A f :=
  (mem_cos hf (Cut.neg_mem _ (hf.apply_mem _))).mpr (neg_add_cancel _)

theorem map_cos : (A.snd B).map (cos A f) = B.full :=
  le_antisymm (map_le_full ..) fun y hy =>
    ⟨_, cos_graph hf y, by rw [snd_zip, id_apply hy]⟩

theorem eq_of_cos {g : C.Arr} (hg : g :ₒ B ⟶ A) (e : cos A f = cos A g) : f = g := by
  refine hf.ext hg fun y _ => ?_
  exact neg_add_eq_zero.mp ((mem_cos hg (Cut.neg_mem _ (hf.apply_mem y))).mp (e ▸ cos_graph hf y))
end

variable (F : (seed C).Display D) (h : F.Simulation)
include h

theorem cut_graph (f : Hom B A) (u : L ((P C).plus A B)) (e : u.1 = f.arr.graph) :
    F.cut u = cos (F.obj A) (F.arr f) := by
  have e' : u = (seed C).comap ((P C).copair ((P C).id A) f) ⊥ := by
    apply Subtype.ext
    rw [e, Arr.graph, Arr.im, f.on.src, Arr.pair, f.on.tgt]
    rfl
  rw [e', F.cut_comap, F.cut_bot, h.arr_copair, F.arr_id]; rfl

theorem arr_surj {g : D.Arr} (hg : g :ₒ F.obj B ⟶ F.obj A) : ∃ f : Hom B A, F.arr f = g := by
  obtain ⟨u,hu⟩ := h.cut_surj
    (show cos (F.obj A) g ≤ (F.obj ((P C).plus A B)).full by rw [h.obj_plus]; exact cos_le hg)
  have graph : A.IsGraph B u.1 := by
    refine ⟨u.2, ?_, ?_⟩
    · have : (seed C).comap ((P C).inl A B) u = ⊥ := by
        rw [← h.cut_inj, F.cut_comap, hu, F.cut_bot, h.arr_inl]
        exact comap_cos hg
      exact congrArg (fun v => v.1) this
    · have : (seed C).map ((P C).snd A B) u = ⊤ := by
        rw [← h.cut_inj, F.cut_map, hu, F.cut_top, h.arr_snd]
        exact map_cos hg
      exact congrArg (fun v => v.1) this
  obtain ⟨f,hf,e⟩ := graph.exists_arr
  let f' : Hom B A := ⟨f,hf⟩
  exact ⟨f', eq_of_cos (F.arr_on f') hg ((cut_graph F h f' u e.symm).symm.trans hu)⟩

theorem arr_inj (f g : Hom B A) (e : F.arr f = F.arr g) : f.arr = g.arr := by
  let u (f : Hom B A) : L ((P C).plus A B) := ⟨_, f.on.graph_le_full⟩
  have : u f = u g := by
    rw [← h.cut_inj, cut_graph F h f _ rfl, cut_graph F h g _ rfl, e]
  exact (graph_inj (f.par g)).mp (congrArg (fun v => v.1) this)

omit h
def flip (f : C.Arr) := F.arr (A := f.tgt) (B := f.src) ⟨f,f.on_self⟩

theorem flip_on (f : C.Arr) : flip F f :ₒ F.obj f.tgt ⟶ F.obj f.src :=
  F.arr_on _

theorem flip_eq {f : C.Arr} (hf : f :ₒ A ⟶ B) :
    flip F f = F.arr (A := B) (B := A) ⟨f,hf⟩ := by
  obtain ⟨rfl,rfl⟩ := hf
  rfl

theorem flip_zero (A B) : flip F (A.zero B) = (F.obj B).zero (F.obj A) :=
  F.arr_zero B A

theorem flip_add {f g : C.Arr} (p : f.Par g) : flip F (f + g) = flip F f + flip F g := by
  rw [flip_eq F (f := g) p.symm]
  exact F.arr_add (A := f.tgt) (B := f.src) ⟨f,f.on_self⟩ ⟨g,p.symm⟩

include h
theorem flip_comp (g f : C.Arr) : flip F (g ⊚ f) = flip F f ⊚ flip F g := by
  by_cases e : g.src = f.tgt
  · have hg : g :ₒ f.tgt ⟶ g.tgt := ⟨e,rfl⟩
    rw [flip_eq F hg]
    exact @Seed.Display.arr_comp _ _ _ _ _ _ _ _ _ F g.tgt f.tgt f.src
      ⟨f,f.on_self⟩ ⟨g,hg⟩
  · have : (flip F f).src ≠ (flip F g).tgt := by
      rw [(flip_on F f).src, (flip_on F g).tgt]
      exact fun he => e (h.obj_bij.1 he.symm)
    rw [comp_of_ne e, flip_zero, comp_of_ne this, (flip_on F f).tgt, (flip_on F g).src]

theorem flip_bij : Function.Bijective (flip F) := by
  constructor
  · intro f g e
    have hg : g :ₒ f.src ⟶ f.tgt := by
      constructor
      · apply h.obj_bij.1; rw [← (flip_on F f).tgt, e, (flip_on F g).tgt]
      · apply h.obj_bij.1; rw [← (flip_on F f).src, e, (flip_on F g).src]
    rw [flip_eq F f.on_self, flip_eq F hg] at e
    exact arr_inj F h _ _ e
  · intro g
    obtain ⟨B,e⟩ := h.obj_bij.2 g.src
    obtain ⟨A,d⟩ := h.obj_bij.2 g.tgt
    obtain ⟨f,rfl⟩ := arr_surj F h (show g :ₒ F.obj B ⟶ F.obj A from ⟨e.symm,d.symm⟩)
    exact ⟨_, flip_eq F f.on⟩

omit h
theorem exists_simulation (C : Sheet) :
    ∃ D, ∃ F : (seed C).Display D, F.Simulation ∧ F.obj 0 = 0 := by
  obtain ⟨D,F,hs,hz,-⟩ := (weakPB C).exists_simulation 0 (Subtype.ext Ob.full_zero.symm)
  exact ⟨D,F,hs,hz⟩

end Opposite

end OAI.NumberTheory.BSD.RADCOM.Builder
