/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Livery
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Present
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.DisplayWires
import OAI.NumberTheory.BSD.RADCOM.Cat.Factor

/-!
# Construction of a model

Use a simulation of the subobject lattice to realize the admissible arrows.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Envelope.Livery

open Builder Sheet

variable {G : Sheet} (L : Livery G) {A B C : L.Obj}

structure Hom (A B : L.Obj) where
  arr : G.Arr
  adm : L.Adm A B arr

namespace Hom
variable {L}

theorem ext {f g : L.Hom A B} (h : f.arr = g.arr) : f = g := by
  cases f; cases g; cases h; rfl

theorem on (f : L.Hom A B) : f.arr :ₒ L.η A ⟶ L.η B := L.on f.adm
@[simp] theorem src (f : L.Hom A B) : f.arr.src = L.η A := f.on.src
@[simp] theorem tgt (f : L.Hom A B) : f.arr.tgt = L.η B := f.on.tgt
theorem par (f g : L.Hom A B) : f.arr.Par g.arr := f.on.par g.on

instance : Zero (L.Hom A B) := ⟨⟨_, L.zero ..⟩⟩
instance : Add (L.Hom A B) := ⟨fun f g => ⟨_, L.add f.adm g.adm⟩⟩
instance : Neg (L.Hom A B) := ⟨fun f => ⟨_, L.neg f.adm⟩⟩

theorem arr_zero : (0 : L.Hom A B).arr = (L.η A).zero (L.η B) := rfl
theorem arr_add (f g : L.Hom A B) : (f + g).arr = f.arr + g.arr := rfl
theorem arr_neg (f : L.Hom A B) : (-f).arr = -f.arr := rfl

instance : AddCommGroup (L.Hom A B) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := ext (Arr.add_assoc_of (f.par g) (g.par h))
  add_comm f g := ext (Arr.add_comm_of (f.par g))
  add_zero f := ext (Arr.add_zero_arr f.arr _ _)
  zero_add f := ext ((Arr.add_comm_of (par 0 f)).trans (Arr.add_zero_arr f.arr _ _))
  neg_add_cancel f := by
    apply ext
    rw [arr_add, Arr.add_comm_of (par (-f) f), arr_neg, Arr.add_neg_arr, src, tgt, arr_zero]

end Hom

def preadd : Preadd L.Obj L.Hom where
  id A := ⟨_, L.id A⟩
  comp g f := ⟨_, L.comp g.adm f.adm⟩
  plus := L.plus
  inl A B := ⟨_, L.inl A B⟩
  inr A B := ⟨_, L.inr A B⟩
  fst A B := ⟨_, L.fst A B⟩
  snd A B := ⟨_, L.snd A B⟩
  id_comp f := Hom.ext (Arr.id_comp f.tgt)
  comp_id f := Hom.ext (Arr.comp_id f.src)
  comp_assoc _ _ _ := rfl
  comp_add h f g := Hom.ext (Arr.comp_add h.arr (f.par g))
  add_comp f g h := Hom.ext (Arr.add_comp (f.par g) h.arr)
  fst_inl A B := Hom.ext (Ob.fst_inl (L.η A) (L.η B))
  fst_inr A B := Hom.ext (Ob.fst_inr (L.η A) (L.η B))
  snd_inl A B := Hom.ext (Ob.snd_inl (L.η A) (L.η B))
  snd_inr A B := Hom.ext (Ob.snd_inr (L.η A) (L.η B))
  biprod A B := Hom.ext ((Arr.inl_fst_add_inr_snd (L.η A) (L.η B)).trans
    (congrArg Ob.id (L.eta_plus A B).symm))

theorem arr_comp (f : L.Hom B C) (g : L.Hom A B) :
    (L.preadd.comp f g).arr = f.arr ⊚ g.arr := rfl

theorem comp_zero (f : L.Hom B C) (g : L.Hom A B) :
    L.preadd.comp f g = 0 ↔ g.arr.im ≤ f.arr.ker := by
  rw [← Arr.comp_eq_zero_iff (g.tgt.trans f.src.symm), g.src, f.tgt]
  exact ⟨fun h => congrArg Hom.arr h, fun h => Hom.ext h⟩

theorem weak_kernel (f : L.Hom A B) :
    ∃ (K : L.Obj) (i : L.Hom K A), L.preadd.comp f i = 0 ∧
      ∀ ⦃D⦄ (u : L.Hom D A), L.preadd.comp f u = 0 → ∃ w, L.preadd.comp i w = u := by
  obtain ⟨K, k, t, m, e⟩ := L.kernel f.adm
  refine ⟨K, ⟨k, L.adm t⟩, (L.comp_zero ..).mpr e.eq.le, ?_⟩
  intro D u hu
  have on := L.on (L.adm t)
  obtain ⟨w, hw, he⟩ := (Arr.exists_comp_eq_iff m (u.tgt.trans on.tgt.symm)).mpr
    (((L.comp_zero ..).mp hu).trans e.eq.ge)
  rw [u.src, on.src] at hw
  exact ⟨⟨w, L.drop_mono t m hw (he.symm ▸ u.adm)⟩, Hom.ext he⟩

def topo : L.preadd.Pretopology where
  Cover {A B} e := L.Tight A B e.arr ∧ e.arr.Epi
  has_zero := by
    obtain ⟨A, h⟩ := L.has_zero
    refine ⟨A, Hom.ext ?_⟩
    change (L.η A).id = (L.η A).zero (L.η A)
    rw [Arr.eq_zero_iff_im (show (L.η A).id :ₒ L.η A ⟶ L.η A from ⟨rfl,rfl⟩), Ob.im_id, h]
  cancel e f he h := by
    have h' := h.trans (L.preadd.zero_comp e _).symm
    exact Hom.ext (he.2.cancel (by simp) (by simp) (congrArg Hom.arr h'))
  descend e h he kill := by
    obtain ⟨K, k, t, _, ex⟩ := L.kernel e.adm
    have le : e.arr.ker ≤ h.arr.ker := ex.eq.ge.trans
      ((L.comp_zero ..).mp (kill ⟨k, L.adm t⟩ ((L.comp_zero ..).mpr ex.eq.le)))
    obtain ⟨w, hw, eq⟩ := (Arr.exists_eq_comp_iff he.2 (h.src.trans e.src.symm)).mpr le
    rw [e.tgt, h.tgt] at hw
    exact ⟨⟨w, L.drop_epi he.1 he.2 hw (eq.symm ▸ h.adm)⟩, Hom.ext eq⟩
  base_change e f he := by
    obtain ⟨D, p, q, t, ep, a, eq⟩ := L.base_change he.1 he.2 f.adm
    exact ⟨D, ⟨p, L.adm t⟩, ⟨q, a⟩, ⟨t, ep⟩, Hom.ext eq⟩
  factor f := by
    obtain ⟨C, e, m, t, ep, a, mono, eq⟩ := L.factor f.adm
    refine ⟨C, ⟨e, L.adm t⟩, ⟨m, a⟩, ⟨t, ep⟩, ?_, Hom.ext eq⟩
    intro D g h
    apply Hom.ext
    rw [Hom.arr_zero, Arr.eq_zero_iff_im g.on]
    exact bot_unique (((L.comp_zero ..).mp h).trans mono.ker.le)
  weak_kernel f := L.weak_kernel f

/-! ## Pull generic structure onto the representing Sheet -/

variable {L} {S : Sheet} {F : L.topo.seed.Display S} (hF : F.Simulation)

def label : S.Ob ≃ L.Obj where
  toFun := hF.label
  invFun := F.obj
  left_inv := hF.obj_label
  right_inv := hF.label_obj

/-- Lift an arrow between the labels of its endpoints. -/
def preimage (f : S.Arr) : L.Hom (hF.label f.src) (hF.label f.tgt) :=
  (L.topo.full F hF f ⟨(hF.obj_label f.src).symm, (hF.obj_label f.tgt).symm⟩).choose

theorem arr_preimage (f : S.Arr) : F.arr (preimage hF f) = f :=
  (L.topo.full F hF f ⟨(hF.obj_label f.src).symm, (hF.obj_label f.tgt).symm⟩).choose_spec

include hF in
theorem from_any (f : S.Arr) : F.Wire f :=
  ⟨_, _, preimage hF f, arr_preimage hF f⟩

/-- Generic arrow of a Sheet arrow. -/
def generic (f : S.Arr) : G.Arr := (preimage hF f).arr

theorem generic_arr (u : L.Hom A B) : generic hF (F.arr u) = u.arr := by
  have aux {A' B'} (v : L.Hom A' B') (h : F.arr v = F.arr u) : v.arr = u.arr := by
    obtain rfl : A' = A := hF.obj_bij.1 (by simpa using congrArg Arr.src h)
    obtain rfl : B' = B := hF.obj_bij.1 (by simpa using congrArg Arr.tgt h)
    exact congrArg Hom.arr (L.topo.faithful F hF h)
  exact aux _ (arr_preimage hF (F.arr u))

def map : S.Map G :=
  Sheet.Map.ofTotal
    (fun X => L.η (hF.label X))
    (generic hF)
    (fun f => (preimage hF f).src)
    (fun f => (preimage hF f).tgt)
    (fun X => by
      obtain ⟨A, rfl⟩ := hF.obj_bij.2 X
      rw [← F.arr_id, generic_arr, hF.label_obj]
      rfl)
    (fun f g h => by
      obtain ⟨_, _, u, v, rfl, rfl⟩ := hF.wire_par h (from_any hF f) (from_any hF g)
      rw [← F.arr_add, generic_arr, generic_arr, generic_arr]
      rfl)
    (fun g f h => by
      obtain ⟨_, _, _, u, v, rfl, rfl⟩ := hF.wire_mid h (from_any hF g) (from_any hF f)
      rw [← F.arr_comp, generic_arr, generic_arr, generic_arr, arr_comp])

theorem faithful : (map hF).Faithful := by
  constructor
  intro f g p _ _ h
  change generic hF f = generic hF g at h
  obtain ⟨_, _, u, v, rfl, rfl⟩ := hF.wire_par p (from_any hF f) (from_any hF g)
  rw [generic_arr, generic_arr] at h
  rw [Hom.ext h]

def model : L.Model (map hF) where
  label := label hF
  plus X Y := by
    obtain ⟨A, rfl⟩ := hF.obj_bij.2 X
    obtain ⟨B, rfl⟩ := hF.obj_bij.2 Y
    change hF.label _ = L.plus (hF.label _) (hF.label _)
    rw [← hF.obj_plus, hF.label_obj, hF.label_obj, hF.label_obj]
    rfl
  eta _ := rfl
  fst X Y := by
    change generic hF _ = (L.η (hF.label X)).fst (L.η (hF.label Y))
    obtain ⟨A, rfl⟩ := hF.obj_bij.2 X
    obtain ⟨B, rfl⟩ := hF.obj_bij.2 Y
    rw [← hF.arr_fst, generic_arr, hF.label_obj, hF.label_obj]
    rfl
  snd X Y := by
    change generic hF _ = (L.η (hF.label X)).snd (L.η (hF.label Y))
    obtain ⟨A, rfl⟩ := hF.obj_bij.2 X
    obtain ⟨B, rfl⟩ := hF.obj_bij.2 Y
    rw [← hF.arr_snd, generic_arr, hF.label_obj, hF.label_obj]
    rfl
  adm f := (preimage hF f).adm
  lift {X Y g} h :=
    let u : L.Hom (hF.label X) (hF.label Y) := ⟨g, h⟩
    ⟨F.arr u, by simpa only [hF.obj_label] using F.arr_on u, generic_arr hF u⟩
  epi {f} := by
    obtain ⟨_, _, u, rfl⟩ := from_any hF f
    have he : (map hF).arr (F.arr u) = u.arr := generic_arr hF u
    change L.Tight (hF.label _) (hF.label _) _ → _
    rw [F.src_arr, F.tgt_arr, hF.label_obj, hF.label_obj, he]
    exact fun h e => L.topo.send_cover F u ⟨h, e⟩

public theorem exists_model (L : Livery G) :
    ∃ (S : Sheet) (_ : S.Reg) (Q : S.Map G), Q.Total ∧ Q.Faithful ∧ Nonempty (L.Model Q) := by
  obtain ⟨S, F, hF, ⟨r⟩⟩ := L.topo.exists_rep
  exact ⟨S, r, map hF, ⟨fun _ => trivial⟩, faithful hF, ⟨model hF⟩⟩

end OAI.NumberTheory.BSD.RADCOM.Envelope.Livery
