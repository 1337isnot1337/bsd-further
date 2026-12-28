/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Lift
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Ext

/-!
# Literal inverse of an object-bijective functor

Under Total, Full, Faithful and ObBijective, `F.inverse` is a strict
two-sided inverse. All relevant classes (PP assuming additionally
Embeds) transfer. In particular if Sym, the coherence data are inverse
too in the sense that the two composites have identity coherences,
regardless of strictness of F.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

open Ob Arr
variable {C D E : Sheet}

class ObBijective (F : C.Map D) : Prop where
  bijective : Function.Bijective F.ob

variable (F : C.Map D)

theorem arr_injective_of [F.Total] [F.Faithful] (h : Function.Injective F.ob) :
    Function.Injective F.arr := by
  intro f g e
  have s : f.src = g.src := h (by rw [← F.src_arr, ← F.src_arr, e])
  have t : f.tgt = g.tgt := h (by rw [← F.tgt_arr, ← F.tgt_arr, e])
  rwa [← F.arr_inj (by wt) (by wt) (by wt)]

theorem ob_bijective [F.ObBijective] : Function.Bijective F.ob :=
  ObBijective.bijective

variable [F.Total] [F.ObBijective]

def inverseData : D.idMap.LiftData F where
  l Y := F.link (Function.surjInv F.ob_bijective.surjective Y)
  tgt {Y} _ := (F.tgt_link (by wt)).trans
    (Function.rightInverse_surjInv F.ob_bijective.surjective Y)

variable [F.Full] [F.Faithful]

def inverse : D.Map C := F.inverseData.lift

instance : F.inverse.Total := by unfold inverse; infer_instance

private theorem isId_compare : F.inverseData.compare.IsId := by
  intro Y _
  rwₒ [LiftData.compare_app, comp_ob, ← F.inverseData.src_l]
  unfold inverseData
  exact (F.iso_link (by wt)).trans (by dsimp; rwₒ [src_link])

@[simp, wt 1500] theorem ob_inverse (Y) : F.ob (F.inverse.ob Y) = Y :=
  F.isId_compare.ob (X := Y) (by wt)

@[simp, wt 1500] theorem inverse_ob (X) : F.inverse.ob (F.ob X) = X :=
  F.ob_bijective.injective (F.ob_inverse _)

instance : F.inverse.ObBijective where
  bijective :=
    ⟨fun {X Y} h => (F.ob_inverse X).symm.trans ((congrArg F.ob h).trans (F.ob_inverse Y)),
     fun X => ⟨_, F.inverse_ob X⟩⟩

@[simp] theorem arr_inverse (f) : F.arr (F.inverse.arr f) = f :=
  F.isId_compare.arr (f := f) (by wt) (by wt)

theorem arr_bijective : Function.Bijective F.arr :=
  ⟨F.arr_injective_of F.ob_bijective.injective, fun _ => ⟨_, F.arr_inverse _⟩⟩

@[simp] theorem inverse_arr (f) : F.inverse.arr (F.arr f) = f :=
  F.arr_bijective.injective (F.arr_inverse _)

section
variable [F.PP] [F.Embeds]

instance : F.inverse.PP := by unfold inverse; infer_instance

@[simp] theorem cut_inverse (V) : F.cut (F.inverse.cut V) = V := by
  induction V using Cut.induction_sup with
  | single Y V v => exact F.isId_compare.cut F.inverseData.respects_compare (by wt) v
  | sup _ _ h k => rw [cut_sup, cut_sup, h, k]

end

variable [C.Tensor] [D.Tensor]

variable [F.Sym]

instance : F.inverse.Sym := by unfold inverse; infer_instance

theorem unit_inverse : F.unit ⊚ F.arr F.inverse.unit = 1 :=
  (F.isId_compare.unit F.inverseData.monoidal_compare).trans D.idMap.unit_eq_one

theorem split_inverse (X Y) :
    F.split (F.inverse.ob X) (F.inverse.ob Y) ⊚ F.arr (F.inverse.split X Y) = (X * Y).id :=
  (F.isId_compare.split F.inverseData.monoidal_compare (X := X) (Y := Y)
    (by wt) (by wt)).trans (D.idMap.split_id (by wt) (by wt))

instance [F.StrictMul] : F.inverse.StrictMul where
  unit_one := by
    apply F.arr_bijective.injective
    have e := F.unit_inverse
    rwₒ [unit_eq_one, ← id_one, id_comp, id_one] at e
    rw [e, arr_one]
  split_id X Y _ _ := by
    apply F.arr_bijective.injective
    have e := F.split_inverse X Y
    rwₒ [split_id, id_comp] at e
    rwₒ [e, arr_id, ob_mul, ob_inverse, ob_inverse]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
