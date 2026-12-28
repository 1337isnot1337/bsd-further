/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Kit

/-! The dual sheet `C.Back` and the maps to and from it. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet}

/-- Opaque boundary for package data. -/
opaque BackKit.pick (C : Sheet) : {k : C.BackKit // k.Laws} :=
  ⟨_, (exists_backKit C).choose_spec⟩

def backKit (C : Sheet) : C.BackKit := (BackKit.pick C).val

theorem backKit_laws (C : Sheet) : C.backKit.Laws := (BackKit.pick C).property

def Back (C : Sheet) : Sheet := C.backKit.cat

instance [C.Ab] : C.Back.Ab := C.backKit.ab
instance [C.Tensor] : C.Back.Tensor := C.backKit.tens
instance [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] : C.Back.Rectangle := C.backKit.rect
instance [C.Tensor] [C.Biexact] : C.Back.Biexact := C.backKit.bi
instance [C.Length] : C.Back.Length := C.backKit.length
instance [C.Length] [C.Ranked] : C.Back.Ranked := C.backKit.ranked
instance [C.Length] [C.Complete] : C.Back.Complete := C.backKit.complete
instance [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.Length] [C.ProductLength] :
    C.Back.ProductLength := C.backKit.prod

def Ob.back : C.Ob → C.Back.Ob := C.backKit.ob
def Ob.front : C.Back.Ob → C.Ob := C.backKit.ob.symm
def Arr.back : C.Arr → C.Back.Arr := C.backKit.arr
def Arr.front : C.Back.Arr → C.Arr := C.backKit.arr.symm

/-- From the primal cut to a cut on `X.back`. First clip to `X`. -/
def Ob.perp : C.Ob → C.Cut → C.Back.Cut := C.backKit.perp

/-- From a cut on `X.back` (else first clip) to a primal cut. -/
def Ob.orth : C.Ob → C.Back.Cut → C.Cut := C.backKit.orth

def Charge.back : C.Charge → C.Back.Charge := C.backKit.charge

namespace Ob

@[simp] theorem front_back (X : C.Ob) : X.back.front = X :=
  C.backKit.ob.symm_apply_apply X

@[simp] theorem back_front (Y : C.Back.Ob) : Y.front.back = Y :=
  C.backKit.ob.apply_symm_apply Y

@[simp] theorem back_zero : (0 : C.Ob).back = 0 :=
  C.backKit_laws.ob_zero

@[simp] theorem back_plus (X Y : C.Ob) : (X ⊞ Y).back = X.back ⊞ Y.back :=
  C.backKit_laws.ob_plus X Y

theorem perp_le (X : C.Ob) (U : C.Cut) : X.perp U ≤ X.back.full :=
  C.backKit_laws.perp_le X U

theorem orth_le (X : C.Ob) (V : C.Back.Cut) : X.orth V ≤ X.full :=
  C.backKit_laws.orth_le X V

theorem perp_anti (X : C.Ob) : Antitone X.perp :=
  C.backKit_laws.perp_anti X

theorem orth_anti (X : C.Ob) : Antitone X.orth :=
  C.backKit_laws.orth_anti X

theorem perp_orth_inf (X : C.Ob) (V : C.Back.Cut) :
    X.perp (X.orth V) = V ⊓ X.back.full :=
  C.backKit_laws.perp_orth X V

theorem orth_perp_inf (X : C.Ob) (U : C.Cut) :
    X.orth (X.perp U) = U ⊓ X.full :=
  C.backKit_laws.orth_perp X U

theorem perp_orth {X : C.Ob} {V : C.Back.Cut} (h : V ≤ X.back.full) :
    X.perp (X.orth V) = V := by rw [perp_orth_inf, inf_of_le_left h]

theorem orth_perp {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    X.orth (X.perp U) = U := by rw [orth_perp_inf, inf_of_le_left h]

@[simp] theorem back_id (X : C.Ob) : X.id.back = X.back.id :=
  C.backKit_laws.arr_id X

theorem back_incl [C.Ab] (X : C.Ob) (U : C.Cut) :
    (X.incl U).back = X.back.proj (X.perp U) :=
  C.backKit_laws.arr_incl X U

theorem back_proj [C.Ab] (X : C.Ob) (U : C.Cut) :
    (X.proj U).back = X.back.incl (X.perp U) :=
  C.backKit_laws.arr_proj X U

theorem back_fst (X Y : C.Ob) : (X.fst Y).back = X.back.inl Y.back :=
  C.backKit_laws.arr_fst X Y

theorem back_snd (X Y : C.Ob) : (X.snd Y).back = X.back.inr Y.back :=
  C.backKit_laws.arr_snd X Y

theorem len_perp [C.Length] {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    len (X.perp U) = X.rk - len U :=
  C.backKit_laws.len_perp h

variable [C.Tensor]

@[simp] theorem back_one : (1 : C.Ob).back = 1 :=
  C.backKit_laws.ob_one

theorem back_mul (X Y : C.Ob) : (X * Y).back = X.back * Y.back :=
  C.backKit_laws.ob_mul X Y

theorem back_swap (X Y : C.Ob) : (X.swap Y).back = Y.back.swap X.back :=
  C.backKit_laws.arr_swap X Y

end Ob

theorem Charge.back_perp (q : C.Charge) {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    q.back (X.perp U) = q.obj X - q U :=
  C.backKit_laws.charge_perp q h

namespace Arr

@[simp] theorem front_back (f : C.Arr) : f.back.front = f :=
  C.backKit.arr.symm_apply_apply f

@[simp] theorem back_front (g : C.Back.Arr) : g.front.back = g :=
  C.backKit.arr.apply_symm_apply g

theorem back_on (f : C.Arr) : f.back :ₒ f.tgt.back ⟶ f.src.back :=
  C.backKit_laws.arr_on f

@[simp] theorem src_back (f : C.Arr) : f.back.src = f.tgt.back := f.back_on.src
@[simp] theorem tgt_back (f : C.Arr) : f.back.tgt = f.src.back := f.back_on.tgt

theorem back_add_of_par {f g : C.Arr} (h : f.Par g) :
    (f + g).back = f.back + g.back :=
  C.backKit_laws.arr_add h

theorem back_mul [C.Tensor] (f g : C.Arr) : (f * g).back = f.back * g.back :=
  C.backKit_laws.arr_mul f g

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
