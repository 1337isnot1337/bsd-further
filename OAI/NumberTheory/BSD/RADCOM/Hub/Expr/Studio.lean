/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Plus

/-!
# The universal Studio on letters

Wires modulo equality in all Sheet models. We need the universal property
only with respect to Sheets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Log
open Sheet
variable {I : Type 1} {C : Sheet} [C.Tensor] {x y z u : Expr I}

lemma Wire.On.src_eval {w : Wire I} (h : w.On x y) (a : I → C.Ob) :
    (w.eval a).src = x.eval a := by
  induction h <;> simp [Wire.eval, *]

lemma Wire.On.tgt_eval {w : Wire I} (h : w.On x y) (a : I → C.Ob) :
    (w.eval a).tgt = y.eval a := by
  induction h <;> simp [Wire.eval, *]

def Wire.eqv (x y : Expr I) : Setoid {w : Wire I // w.On x y} where
  r f g := ∀ {D : Sheet} [D.Tensor] (a : I → D.Ob), f.val.eval a = g.val.eval a
  iseqv := by
    constructor
    · intros; rfl
    · intro _ _ h _ _ a; exact (h a).symm
    · intro _ _ _ h k _ _ a; exact (h a).trans (k a)

def Hom (x y : Expr I) := Quotient (Wire.eqv x y)

def Wire.hom (w : Wire I) (hw : w.On x y) : Hom x y :=
  Quotient.mk _ ⟨w,hw⟩

namespace Hom

def eval (a : I → C.Ob) : Hom x y → C.Arr :=
  Quotient.lift (fun w => w.val.eval a) (fun _ _ h => h a)

lemma eval_hom (a : I → C.Ob) (w : Wire I) (hw : w.On x y) :
    (w.hom hw).eval a = w.eval a := rfl

lemma ext {f g : Hom x y}
    (h : ∀ {D : Sheet} [D.Tensor] (a : I → D.Ob), f.eval a = g.eval a) :
    f = g := by
  induction f, g using Quotient.inductionOn₂
  exact Quotient.sound h

@[simp] lemma src_eval (a : I → C.Ob) (f : Hom x y) :
    (f.eval a).src = x.eval a := by
  induction f using Quotient.inductionOn with
  | _ w => exact w.property.src_eval a

@[simp] lemma tgt_eval (a : I → C.Ob) (f : Hom x y) :
    (f.eval a).tgt = y.eval a := by
  induction f using Quotient.inductionOn with
  | _ w => exact w.property.tgt_eval a

instance : Add (Hom x y) :=
  ⟨Quotient.map₂ (fun f g => ⟨.add f.val g.val, .add f.property g.property⟩) (by
    intro f f' hf g g' hg _ _ a
    simp only [Wire.eval, hf a, hg a])⟩

@[simp] lemma eval_add (a : I → C.Ob) (f g : Hom x y) :
    eval a (f + g) = eval a f + eval a g := by
  induction f, g using Quotient.inductionOn₂
  rfl

instance : Neg (Hom x y) :=
  ⟨Quotient.map (fun f => ⟨.neg f.val, .neg f.property⟩) (by
    intro f f' hf _ _ a
    simp only [Wire.eval, hf a])⟩

@[simp] lemma eval_neg (a : I → C.Ob) (f : Hom x y) : eval a (-f) = -(eval a f) := by
  induction f using Quotient.inductionOn
  rfl

def comp : Hom y z → Hom x y → Hom x z :=
  Quotient.map₂ (fun g f => ⟨.comp g.val f.val, .comp g.property f.property⟩) (by
    intro g g' hg f f' hf _ _ a
    simp only [Wire.eval, hg a, hf a])

def mul : Hom x y → Hom z u → Hom (x * z) (y * u) :=
  Quotient.map₂ (fun f g => ⟨.mul f.val g.val, .mul f.property g.property⟩) (by
    intro f f' hf g g' hg _ _ a
    simp only [Wire.eval, hf a, hg a])

def id (x : Expr I) : Hom x x :=
  (Wire.id x).hom (.id x)
@[simp] lemma eval_id (a : I → C.Ob) (x : Expr I) :
    eval a (id x) = (x.eval a).id := rfl

def zero (x y : Expr I) : Hom x y :=
  (Wire.zero x y).hom (.zero x y)
@[simp] lemma eval_zero (a : I → C.Ob) (x y : Expr I) :
    eval a (zero x y) = (x.eval a).zero (y.eval a) := rfl

def fst (x y : Expr I) : Hom (x ⊞ y) x :=
  (Wire.fst x y).hom (.fst x y)
@[simp] lemma eval_fst (a : I → C.Ob) (x y : Expr I) :
    eval a (fst x y) = (x.eval a).fst (y.eval a) := rfl

def snd (x y : Expr I) : Hom (x ⊞ y) y :=
  (Wire.snd x y).hom (.snd x y)
@[simp] lemma eval_snd (a : I → C.Ob) (x y : Expr I) :
    eval a (snd x y) = (x.eval a).snd (y.eval a) := rfl

def inl (x y : Expr I) : Hom x (x ⊞ y) :=
  (Wire.inl x y).hom (.inl x y)
@[simp] lemma eval_inl (a : I → C.Ob) (x y : Expr I) :
    eval a (inl x y) = (x.eval a).inl (y.eval a) := rfl

def inr (x y : Expr I) : Hom y (x ⊞ y) :=
  (Wire.inr x y).hom (.inr x y)
@[simp] lemma eval_inr (a : I → C.Ob) (x y : Expr I) :
    eval a (inr x y) = (x.eval a).inr (y.eval a) := rfl

def swap (x y : Expr I) : Hom (x * y) (y * x) :=
  (Wire.swap x y).hom (.swap x y)
@[simp] lemma eval_swap (a : I → C.Ob) (x y : Expr I) :
    eval a (swap x y) = (x.eval a).swap (y.eval a) := rfl

instance : Zero (Hom x y) := ⟨zero x y⟩

@[simp] lemma eval_zero' (a : I → C.Ob) : eval a (0 : Hom x y) = (x.eval a).zero (y.eval a) :=
  eval_zero a x y
@[simp] lemma eval_comp (a : I → C.Ob) (g : Hom y z) (f : Hom x y) :
    eval a (g.comp f) = eval a g ⊚ eval a f := by
  induction f, g using Quotient.inductionOn₂
  rfl
@[simp] lemma eval_mul (a : I → C.Ob) (f : Hom x y) (g : Hom z u) :
    eval a (f.mul g) = eval a f * eval a g := by
  induction f, g using Quotient.inductionOn₂
  rfl

instance : AddCommGroup (Hom x y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := by apply ext; intros; simp; apply Arr.add_assoc_of <;> simp
  add_zero f := by apply ext; intros; simp [Arr.add_zero_arr]
  zero_add f := by
    apply ext; intros; simp; rw [Arr.add_comm_of, Arr.add_zero_arr]; simp
  add_comm f g := by apply ext; intros; simp; apply Arr.add_comm_of; simp
  neg_add_cancel f := by
    apply ext; intros; simp; rw [Arr.add_comm_of, Arr.add_neg_arr] <;> simp

@[reducible] def pad (I : Type 1) : Builder.Preadd (Expr I) Hom where
  id := id
  comp := comp
  plus := (· ⊞ ·)
  inl := inl
  inr := inr
  fst := fst
  snd := snd
  id_comp f := by apply ext; intros; simp
  comp_id f := by apply ext; intros; simp
  comp_assoc f g h := by apply ext; intros; simp; rfl
  comp_add h f g := by apply ext; intros; simp; apply Arr.comp_add; simp
  add_comp f g h := by apply ext; intros; simp; apply Arr.add_comp; simp
  fst_inl x y := by apply ext; intros; simp
  fst_inr x y := by apply ext; intros; simp
  snd_inl x y := by apply ext; intros; simp
  snd_inr x y := by apply ext; intros; simp
  biprod x y := by
    apply ext; intros
    simp
    apply Arr.ext
    · rfl
    · rfl
    · intro z
      rw [Arr.add_apply]
      · exact Ob.zip_fst_snd _ _ _
      · exact ⟨rfl,rfl⟩

@[simp] lemma eval_transport (a : I → C.Ob) (h : x = y) :
    eval a ((pad I).transport h) = (x.eval a).id := by
  cases h
  exact eval_id ..

end Hom

@[reducible] def studio (I : Type 1) : Studio where
  Obj := Expr I
  Hom := Hom
  toPreadd := Hom.pad I
  zero := 0
  tensor := Hom.mul
  braid := Hom.swap
  id_zero := by
    apply Hom.ext; intros; simp
    refine Arr.ext rfl rfl fun z => ?_
    simpa using (Ob.id 0).apply_mem z
  tensor_id x y := by apply Hom.ext; intros; simp [Ob.id_mul]
  tensor_comp f g h k := by
    apply Hom.ext; intros; simp; rw [Arr.comp_mul_comp] <;> simp
  tensor_add f g h := by apply Hom.ext; intros; simp; rw [Arr.mul_add_arr]; simp
  tensor_one f := by apply Hom.ext; intros; simp [Ob.id_one]
  one_tensor f := by apply Hom.ext; intros; simp [Ob.id_one]
  tensor_assoc f g h := by apply Hom.ext; intros; simp [mul_assoc]
  braid_braid x y := by apply Hom.ext; intros; simp
  braid_nat f g := by apply Hom.ext; intros; simp; apply Ob.swap_nat_on <;> simp
  braid_mul x y z := by
    apply Hom.ext; intros
    simp [mul_assoc]
    exact Tensor.braid_mul ..

end OAI.NumberTheory.BSD.RADCOM.Log
