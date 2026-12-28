/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Log
open Sheet

variable {I J : Type 1}

inductive Term (I : Type 1)
  | atom (i : I)
  | zero
  | one
  | plus (x y : Term I)
  | mul (x y : Term I)

variable {α : Type 1} [Zero α] [HasPlus α] [Monoid α]

def Term.eval (g : I → α) : Term I → α
  | .atom i => g i
  | .zero => 0
  | .one => 1
  | .plus x y => x.eval g ⊞ y.eval g
  | .mul x y => x.eval g * y.eval g

def Term.eqv (I : Type 1) : Setoid (Term I) where
  r x y := ∀ {D : Type 1} [Zero D] [HasPlus D] [Monoid D] (g : I → D), x.eval g = y.eval g
  iseqv := by
    constructor
    · intros; rfl
    · intro x y h _ _ _ _ g; exact (h g).symm
    · intro x y z h k _ _ _ _ g; exact (h g).trans (k g)

def Expr (I : Type 1) := Quotient (Term.eqv I)

def Term.code : Term I → Expr I := Quotient.mk _

namespace Expr

def eval (g : I → α) : Expr I → α :=
  Quotient.lift (Term.eval g) (fun _ _ h => h g)

lemma ext {x y : Expr I}
    (h : ∀ {D : Type 1} [Zero D] [HasPlus D] [Monoid D] (g : I → D), x.eval g = y.eval g) :
    x = y := by
  induction x, y using Quotient.inductionOn₂
  exact Quotient.sound h

def atom (i : I) : Expr I := (Term.atom i).code
instance : Zero (Expr I) := ⟨Term.zero.code⟩
instance : One (Expr I) := ⟨Term.one.code⟩
instance : HasPlus (Expr I) :=
  ⟨Quotient.map₂ Term.plus (by
    intro x y h z w k _ _ _ _ g
    simp [Term.eval, h g, k g])⟩
instance : Mul (Expr I) :=
  ⟨Quotient.map₂ Term.mul (by
    intro x y h z w k _ _ _ _ g
    simp [Term.eval, h g, k g])⟩

@[simp] lemma eval_atom (g : I → α) (i : I) : (atom i).eval g = g i := rfl
@[simp] lemma eval_zero (g : I → α) : eval g 0 = 0 := rfl
@[simp] lemma eval_one (g : I → α) : eval g 1 = 1 := rfl
@[simp] lemma eval_plus (g : I → α) (x y : Expr I) :
    eval g (x ⊞ y) = eval g x ⊞ eval g y := by
  induction x, y using Quotient.inductionOn₂; rfl
@[simp] lemma eval_mul (g : I → α) (x y : Expr I) :
    eval g (x * y) = eval g x * eval g y := by
  induction x, y using Quotient.inductionOn₂; rfl

instance : Monoid (Expr I) where
  one_mul x := by apply ext; intros; simp
  mul_one x := by apply ext; intros; simp
  mul_assoc x y z := by apply ext; intros; simp [mul_assoc]

@[elab_as_elim, induction_eliminator] lemma induction
    {motive : Expr I → Prop}
    (atom : ∀ i, motive (.atom i))
    (zero : motive 0)
    (one : motive 1)
    (plus : ∀ x y, motive x → motive y → motive (x ⊞ y))
    (mul : ∀ x y, motive x → motive y → motive (x * y))
    (x : Expr I) : motive x := by
  induction x using Quotient.inductionOn with | _ x =>
  induction x with
  | atom i => exact atom i
  | zero => exact zero
  | one => exact one
  | plus x y h k => exact plus _ _ h k
  | mul x y h k => exact mul _ _ h k

@[simp] lemma eval_eval (f : I → Expr J) (g : J → α) (x : Expr I) :
    eval g (eval f x) = eval (fun i => eval g (f i)) x := by
  induction x <;> simp [*]

@[simp] lemma eval_self (x : Expr I) : eval atom x = x := by
  induction x <;> simp [*]

end Expr

/-- Raw arrow syntax. `Wire.On w x y` types a wire from `x` to `y`. -/
inductive Wire (I : Type 1)
  | id (x : Expr I)
  | zero (x y : Expr I)
  | fst (x y : Expr I)
  | snd (x y : Expr I)
  | inl (x y : Expr I)
  | inr (x y : Expr I)
  | add (f g : Wire I)
  | neg (f : Wire I)
  | comp (g f : Wire I)
  | mul (f g : Wire I)
  | swap (x y : Expr I)

namespace Wire

/-- The typing rules enforce matching endpoints at addition and composition. -/
inductive On : Wire I → Expr I → Expr I → Prop
  | id (x) : On (.id x) x x
  | zero (x y) : On (.zero x y) x y
  | fst (x y) : On (.fst x y) (x ⊞ y) x
  | snd (x y) : On (.snd x y) (x ⊞ y) y
  | inl (x y) : On (.inl x y) x (x ⊞ y)
  | inr (x y) : On (.inr x y) y (x ⊞ y)
  | swap (x y) : On (.swap x y) (x * y) (y * x)
  | add {f g x y} : On f x y → On g x y → On (.add f g) x y
  | neg {f x y} : On f x y → On (.neg f) x y
  | comp {g f x y z} : On g y z → On f x y → On (.comp g f) x z
  | mul {f g x y z u} : On f x y → On g z u → On (.mul f g) (x * z) (y * u)

noncomputable def eval {C : Sheet} [C.Tensor] (a : I → C.Ob) : Wire I → C.Arr
  | .id x => (x.eval a).id
  | .zero x y => (x.eval a).zero (y.eval a)
  | .fst x y => (x.eval a).fst (y.eval a)
  | .snd x y => (x.eval a).snd (y.eval a)
  | .inl x y => (x.eval a).inl (y.eval a)
  | .inr x y => (x.eval a).inr (y.eval a)
  | .add f g => f.eval a + g.eval a
  | .neg f => -f.eval a
  | .comp f g => f.eval a ⊚ g.eval a
  | .mul f g => f.eval a * g.eval a
  | .swap x y => (x.eval a).swap (y.eval a)

end Wire
end OAI.NumberTheory.BSD.RADCOM.Log
