/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps

/-!
# Choosing a link with prescribed source and target
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι} {C : ι → Sheet} [∀ i, (C i).Length]
variable {X : ∀ i, (C i).Ob} [Small.{1} ι]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {x : D.Ob} {P : F.UPLink → Prop}

@[no_expose] def pick (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) : F.UPLink := h.choose

theorem pick_spec (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l)
    : (pick h).src = X ∧ (pick h).tgt = x ∧ P (pick h) :=
  h.choose_spec

/-- Source and target are definitional. -/
def select (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) : F.UPLink where
  src := X
  tgt := x
  fits := (pick_spec h).1 ▸ (pick h).fits
  dom := (pick_spec h).1 ▸ (pick h).dom
  iso := (pick h).iso
  iso_on := by
    simpa only [(pick_spec h).1, (pick_spec h).2.1] using (pick h).iso_on
  isIso := (pick h).isIso

theorem select_spec (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) : P (select h) := by
  have e : pick h = select h := ext (pick_spec h).1 rfl
  exact e ▸ (pick_spec h).2.2

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
