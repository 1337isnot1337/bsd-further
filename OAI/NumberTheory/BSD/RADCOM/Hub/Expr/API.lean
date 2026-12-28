/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Expr.Studio

/-!
# More operations in free Studio

Induction principle. Evaluation simplifications in Studio notation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Log.Hom
open Sheet
variable {I : Type 1} {x y z u : Expr I}

/-- Induction for well-wired arrows in the free studio. -/
@[elab_as_elim, induction_eliminator] lemma induction
    {motive : (x y : Expr I) → Hom x y → Prop}
    (id : ∀ x, motive x x (.id x))
    (zero : ∀ x y, motive x y 0)
    (fst : ∀ x y, motive _ _ (.fst x y))
    (snd : ∀ x y, motive _ _ (.snd x y))
    (inl : ∀ x y, motive _ _ (.inl x y))
    (inr : ∀ x y, motive _ _ (.inr x y))
    (swap : ∀ x y, motive _ _ (.swap x y))
    (add : ∀ {x y} (f g : Hom x y), motive x y f → motive x y g → motive x y (f+g))
    (neg : ∀ {x y} (f : Hom x y), motive x y f → motive x y (-f))
    (comp : ∀ {x y z} (g : Hom y z) (f : Hom x y),
      motive y z g → motive x y f → motive x z (g.comp f))
    (mul : ∀ {x y z u} (f : Hom x y) (g : Hom z u),
      motive x y f → motive z u g → motive _ _ (f.mul g))
    {x y} (f : Hom x y) : motive x y f := by
  induction f using Quotient.inductionOn with
  | _ w =>
    obtain ⟨w, hw⟩ := w
    change motive x y (w.hom hw)
    induction hw with
    | id x => exact id x
    | zero x y => exact zero x y
    | fst x y => exact fst x y
    | snd x y => exact snd x y
    | inl x y => exact inl x y
    | inr x y => exact inr x y
    | swap x y => exact swap x y
    | add _ _ ih ig => exact add _ _ ih ig
    | neg _ ih => exact neg _ ih
    | comp _ _ ig ih => exact comp _ _ ig ih
    | mul _ _ ih ig => exact mul _ _ ih ig

variable {C : Sheet} [C.Tensor] (a : I → C.Ob)

@[simp] lemma eval_whisker (f : Hom y z) :
    eval a ((studio I).whisker x f) = (x.eval a).id * eval a f := by
  simp [Studio.whisker]

lemma on_eval (f : Hom x y) : eval a f :ₒ x.eval a ⟶ y.eval a :=
  ⟨src_eval .., tgt_eval ..⟩

end OAI.NumberTheory.BSD.RADCOM.Log.Hom

namespace OAI.NumberTheory.BSD.RADCOM.Log
open Sheet

variable {I J K : Type 1} {α : Type 1} [Zero α] [HasPlus α] [Monoid α]

def Expr.rename (f : I → J) (x : Expr I) : Expr J :=
  x.eval (fun i => .atom (f i))

namespace Expr
variable (f : I → J)

@[simp] lemma rename_one : rename f 1 = 1 := rfl
@[simp] lemma rename_plus (x y : Expr I) :
    rename f (x ⊞ y) = x.rename f ⊞ y.rename f := eval_plus ..
@[simp] lemma rename_mul (x y : Expr I) :
    rename f (x * y) = x.rename f * y.rename f := eval_mul ..

@[simp] lemma eval_rename (a : J → α) (x : Expr I) :
    (x.rename f).eval a = x.eval (a ∘ f) := eval_eval ..

@[simp] lemma rename_rename (g : J → K) (x : Expr I) :
    (x.rename f).rename g = x.rename (g ∘ f) := eval_rename ..

@[simp] lemma rename_id (x : Expr I) : x.rename id = x := eval_self ..

lemma eval_support (x : Expr I) :
    ∃ s : Finset I, ∀ {A : Type 1} [Zero A] [HasPlus A] [Monoid A]
      {f g : I → A}, Set.EqOn f g s → x.eval f = x.eval g := by
  classical
  induction x with
  | atom i => exact ⟨{i}, by intros A _ _ _ f g h; exact h (Finset.mem_singleton_self _)⟩
  | zero | one => exact ⟨∅, by intros; rfl⟩
  | plus x y ih ig | mul x y ih ig =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := ig
    refine ⟨s ∪ t, ?_⟩
    intro A _ _ _ f g h
    simp [hs (f:=f) (g:=g) (fun _ hx => h (Finset.mem_union_left t hx)),
      ht (f:=f) (g:=g) (fun _ hx => h (Finset.mem_union_right s hx))]

lemma rename_support (x : Expr I) :
    ∃ s : Finset I, ∀ {J : Type 1} {f g : I → J},
      Set.EqOn f g s → x.rename f = x.rename g := by
  obtain ⟨s,h⟩ := x.eval_support
  refine ⟨s, ?_⟩
  intro J f g e
  exact h (fun _ i => congrArg atom (e i))

end Expr

namespace Wire
variable (f : I → J)

def rename : Wire I → Wire J
  | .id x => .id (x.rename f)
  | .zero x y => .zero (x.rename f) (y.rename f)
  | .fst x y => .fst (x.rename f) (y.rename f)
  | .snd x y => .snd (x.rename f) (y.rename f)
  | .inl x y => .inl (x.rename f) (y.rename f)
  | .inr x y => .inr (x.rename f) (y.rename f)
  | .swap x y => .swap (x.rename f) (y.rename f)
  | .neg x => .neg (rename x)
  | .add x y => .add (rename x) (rename y)
  | .comp x y => .comp (rename x) (rename y)
  | .mul x y => .mul (rename x) (rename y)

@[simp] lemma rename_rename (g : J → K) (x : Wire I) :
    (x.rename f).rename g = x.rename (g ∘ f) := by
  induction x <;> simp [rename, *]

@[simp] lemma rename_id (x : Wire I) : x.rename _root_.id = x := by
  induction x <;> simp [rename, *]

lemma On.rename {w : Wire I} {x y : Expr I} (h : w.On x y) :
    (w.rename f).On (x.rename f) (y.rename f) := by
  induction h <;> simp only [Wire.rename, Expr.rename_plus, Expr.rename_mul]
  case id => exact .id _
  case zero => exact .zero _ _
  case fst => exact .fst _ _
  case snd => exact .snd _ _
  case inl => exact .inl _ _
  case inr => exact .inr _ _
  case swap => exact .swap _ _
  case add ih ig => exact .add ih ig
  case neg ih => exact .neg ih
  case comp ig ih => exact .comp ig ih
  case mul ih ig => exact .mul ih ig

@[simp] lemma eval_rename {C : Sheet} [C.Tensor] (a : J → C.Ob) (x : Wire I) :
    (x.rename f).eval a = x.eval (a ∘ f) := by
  induction x <;> simp [rename, eval, *]

lemma rename_support (x : Wire I) :
    ∃ s : Finset I, ∀ {J : Type 1} {f g : I → J},
      Set.EqOn f g s → x.rename f = x.rename g := by
  classical
  induction x with
  | id x =>
    obtain ⟨s,h⟩ := x.rename_support
    exact ⟨s, fun e => by simp [rename, h e]⟩
  | neg x ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨s, fun e => by simp [rename, h e]⟩
  | zero x y | fst x y | snd x y | inl x y | inr x y | swap x y =>
    obtain ⟨s,h⟩ := x.rename_support
    obtain ⟨t,k⟩ := y.rename_support
    refine ⟨s ∪ t, ?_⟩
    intro J f g e
    rw [Finset.coe_union, Set.eqOn_union] at e
    simp [rename, h e.1, k e.2]
  | add x y ih ig | comp x y ih ig | mul x y ih ig =>
    obtain ⟨s,h⟩ := ih
    obtain ⟨t,k⟩ := ig
    refine ⟨s ∪ t, ?_⟩
    intro J f g e
    rw [Finset.coe_union, Set.eqOn_union] at e
    simp [rename, h e.1, k e.2]

end Wire
end OAI.NumberTheory.BSD.RADCOM.Log
