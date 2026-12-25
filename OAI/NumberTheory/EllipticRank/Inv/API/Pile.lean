/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Inv.API.Same

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports}

variable (α P) in
def Block.modSame : Setoid (Block α P) := ⟨Same, ⟨Same.refl, Same.symm, Same.trans⟩⟩

variable (α P) in
/-- Juxtapositions modulo `Block.Same`. -/
def Pile := Quotient (Block.modSame α P)

/-- Pass to the monoid of juxtapositions. -/
def Block.pile (A : Block α P) : Pile α P := Quotient.mk _ A

theorem Block.pile_eq {A B : Block α P} : A.pile = B.pile ↔ A.Same B :=
  ⟨Quotient.exact, @Quotient.sound _ (Block.modSame α P) A B⟩

namespace Pile

@[elab_as_elim]
theorem induction {motive : Pile α P → Prop} (x : Pile α P) (h : ∀ A, motive (Block.pile A))
    : motive x :=
  Quotient.inductionOn x h

instance : Zero (Pile α P) := ⟨Block.nil.pile⟩

instance : Add (Pile α P) :=
  ⟨Quotient.lift₂
    (fun A B => (A.prod B).pile)
    fun _ _ _ _ h k => Block.pile_eq.mpr (Block.Same.prod h k)⟩

instance : AddCommMonoid (Pile α P) where
  zero_add x := induction x fun _ => Block.pile_eq.mpr (Block.nil_prod _)
  add_zero x := induction x fun _ => Block.pile_eq.mpr (Block.prod_nil _)
  add_comm x y := induction x fun _ => induction y fun _ => Block.pile_eq.mpr (Block.prod_comm ..)
  add_assoc x y z :=
    induction x fun _ =>
      induction y fun _ => induction z fun _ => Block.pile_eq.mpr (Block.prod_assoc ..)
  nsmul := nsmulRec

end Pile

namespace Block

@[simp]
theorem nil_pile : (nil : Block α P).pile = 0 := rfl

@[simp]
theorem prod_pile (A B : Block α P) : (A.prod B).pile = A.pile + B.pile := rfl

/-- Equivalence splitting off a sigma index. -/
def splitEquiv [DecidableEq ι] (I : ι → Type) (j : ι)
    : (Σ i, I i) ≃ I j ⊕ (Σ i : {i // i ≠ j}, I i) where
  toFun p := if h : p.1 = j then Sum.inl (h ▸ p.2) else Sum.inr ⟨⟨p.1, h⟩, p.2⟩
  invFun := Sum.elim (Sigma.mk j) fun p => ⟨p.1, p.2⟩
  left_inv := by
    rintro ⟨i, x⟩
    by_cases h : i = j
    · subst i; simp
    · simp [h]
  right_inv := by
    rintro (x | ⟨⟨i, h⟩, x⟩)
    · simp
    · simp [h]

variable [Fintype ι]

/-- Split one block from an indexed juxtaposition. -/
theorem split [DecidableEq ι] (A : ι → Block α P) (j : ι)
    : Same (pi A) ((A j).prod (pi (fun i : {i // i ≠ j} => A i))) := by
  let B := (A j).prod (pi fun i : {i // i ≠ j} => A i)
  let e : (pi A).c.I ≃ B.c.I := splitEquiv (fun i => (A i).c.I) j
  let f := Equiv.piSplitAt j (fun i => (A i).c.Ω)
  -- In the reverse direction each summand keeps its original slot, symbol and start.
  have matchSlot (i : (pi A).c.I) :
      (pi A).c.slot i = B.c.slot (e i) ∧ (pi A).s i = B.s (e i) ∧
        ∀ x, Ctx.Reindex.cell (pi A).c i x = Ctx.Reindex.cell B.c (e i) (f x) := by
    obtain ⟨k, rfl⟩ := e.symm.surjective i
    rw [e.apply_symm_apply]
    cases k
    all_goals exact ⟨rfl, rfl, fun _ => rfl⟩
  let r : (pi A).c.Reindex B.c :=
    .ofCell e f (fun i => (matchSlot i).1) (fun i => (matchSlot i).2.2)
  refine Same.of_eq r (fun i => (matchSlot i).2.1) ?_
  change (∑ i, (A i).t.pull (fun x : (∀ i, (A i).c.Ω) => x i))
    = ((A j).t.pull Prod.fst
      + (∑ i : {i // i ≠ j}, (A i).t.pull
          (fun x : (∀ i : {i // i ≠ j}, (A i).c.Ω) => x i)).pull Prod.snd).pull f

  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, Test.add_pull, Test.pull_pull, Test.pull_pull,
    Test.sum_pull]
  simp only [Test.pull_pull]
  rfl

theorem pi_empty [IsEmpty ι] (A : ι → Block α P) : Same (pi A) nil := by
  let C := (pi A).c
  let D := (nil : Block α P).c
  have : IsEmpty C.I := ⟨fun i => isEmptyElim i.1⟩
  have : IsEmpty D.I := inferInstanceAs (IsEmpty Empty)
  let e : C.Ω ≃ D.Ω := {
    toFun _ i := Empty.elim i
    invFun _ i := isEmptyElim i
    left_inv _ := funext (fun i => isEmptyElim i)
    right_inv _ := funext (fun i => Empty.elim i)
  }
  let r : C.Reindex D := ⟨Equiv.equivOfIsEmpty .., e, isEmptyElim, isEmptyElim⟩
  refine Same.of_eq r (fun i => isEmptyElim (α := C.I) i) ?_
  exact Fintype.sum_empty _

/-- Induct on a juxtaposition and a sum over the same indices.
Appending one block adds its summand. The relation must respect `Block.Same`. -/
theorem pi_induction {ι : Type} [Fintype ι] {M : Type*} [AddCommMonoid M]
    (A : ι → Block α P) (g : ι → M) (R : Block α P → M → Prop)
    (congr : ∀ {X Y : Block α P} {b}, X.Same Y → R Y b → R X b)
    (base : R nil 0)
    (step : ∀ i X b, R X b → R (X.prod (A i)) (b + g i)) :
    R (pi A) (∑ i, g i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [Fintype.sum_empty]
    exact congr (pi_empty A) base
  | inr h =>
    obtain ⟨j⟩ := h
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_comm]
    refine congr ((split A j).trans (prod_comm ..)) (step j _ _ ?_)
    exact pi_induction (fun i : {i // i ≠ j} => A i) (fun i => g i) R congr base
      (fun i => step i)
termination_by Fintype.card ι
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := j) (fun h => h rfl)

/-- Indexed juxtaposition computes monoid sum. -/
@[simp]
theorem pi_pile (A : ι → Block α P) : (pi A).pile = ∑ i, (A i).pile := by
  refine pi_induction A (fun i => (A i).pile) (fun X b => X.pile = b) ?_ nil_pile ?_
  · exact fun h e => (pile_eq.mpr h).trans e
  · intro i X b e
    rw [prod_pile, e]

end Block
end OAI.NumberTheory.EllipticRank.Gems
