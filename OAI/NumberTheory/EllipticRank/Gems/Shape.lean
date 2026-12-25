/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Group.TransferInstance

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems

/-- Fixed parameters. -/
structure Grid where
  C : Type
  [finite : Finite C]
  mass : C → ℝ
  mass_nonneg (c) : 0 ≤ mass c
  m : ℕ
  m_big : 1 < m
  /-- Hidden repetitions: shapes and linear maps describe one layer. -/
  Rep : Type
  [repFin : Finite Rep]

attribute [instance] Grid.finite Grid.repFin

instance (g : Grid) : NeZero g.m := ⟨ne_of_gt (lt_trans Nat.zero_lt_one g.m_big)⟩

abbrev Grid.R (g : Grid) := ZMod g.m
abbrev Grid.𝕜 (g : Grid) := g.C → ℤ

/--
A finite family of slots, each with a cell. The (single-layer)
signal group is abstract so finite products can use literal tuples;
it is equipped with coordinates indexed by slots.
Shape mappings are plain linear maps for the ring of integer-valued
functions on cells, i.e. additive maps respecting the cells.
-/
structure Shape (g : Grid) where
  slot : Type
  [finite : Finite slot]
  cell : slot → g.C
  Sig : Type
  [add : AddCommGroup Sig]
  [mod : Module g.𝕜 Sig]
  coord : Sig ≃+ (slot → g.R)
  coord_smul (r : g.𝕜) (x : Sig) (s : slot) : coord (r • x) s = r (cell s) • coord x s

attribute [instance] Shape.finite Shape.add Shape.mod

variable {g : Grid}

/-- Tag a group by a cell (for coherent instance search). -/
@[ext]
structure Layer {C : Type} (c : C) (A : Type) where
  val : A

namespace Layer

variable {C : Type} (c : C) (A : Type)

def equiv : Layer c A ≃ A := ⟨val, mk, fun _ => rfl, fun _ => rfl⟩

instance [Finite A] : Finite (Layer c A) := .of_equiv A (equiv c A).symm

variable [AddCommGroup A]

instance : AddCommGroup (Layer c A) := (equiv c A).addCommGroup
def get : Layer c A ≃+ A := (equiv c A).addEquiv

instance : Module (C → ℤ) (Layer c A) := Module.compHom _ (Pi.evalRingHom _ c)

variable {c A}
theorem smul_def (r : C → ℤ) (x : Layer c A) : r • x = r c • x := rfl

@[simp]
theorem get_smul (r : C → ℤ) (x : Layer c A) : get c A (r • x) = r c • get c A x := by
  rw [smul_def, map_zsmul]

end Layer

namespace Shape

instance (α : Shape g) : Finite α.Sig := .of_equiv _ α.coord.symm.toEquiv

/-- Action on labels of `f : α.Hom β`: `f.compLeft g.Rep` -/
abbrev Label (α : Shape g) := g.Rep → α.Sig

abbrev Hom (α β : Shape g) := α.Sig →ₗ[g.𝕜] β.Sig
abbrev Iso (α β : Shape g) := α.Sig ≃ₗ[g.𝕜] β.Sig

abbrev of (g : Grid) {S : Type} [Finite S] (cell : S → g.C) : Shape g where
  slot := S
  cell := cell
  Sig := (s : S) → Layer (cell s) g.R
  coord := .piCongrRight fun s => Layer.get (cell s) _
  coord_smul r x s := Layer.get_smul r (x s)

abbrev empty (g : Grid) := of g (S := Empty) Empty.elim

instance : Inhabited (Shape g) := ⟨empty g⟩

/-- Shape product; signals are literal pairs. -/
abbrev prod (α β : Shape g) : Shape g where
  slot := α.slot ⊕ β.slot
  cell := Sum.elim α.cell β.cell
  Sig := α.Sig × β.Sig
  coord :=
    (α.coord.prodCongr β.coord).trans
      (LinearEquiv.sumPiEquivProdPi ℤ _ _ (fun _ => g.R)).symm.toAddEquiv
  coord_smul r x s := by
    cases s with
    | inl t => exact α.coord_smul r x.1 t
    | inr t => exact β.coord_smul r x.2 t

/-- Shape product; signals are literal tuples. -/
abbrev pi {ι : Type} [Finite ι] (α : ι → Shape g) : Shape g where
  slot := (i : ι) × (α i).slot
  cell s := (α s.1).cell s.2
  Sig := (i : ι) → (α i).Sig
  coord :=
    (AddEquiv.piCongrRight fun i => (α i).coord).trans
      (LinearEquiv.piCurry ℤ (fun _ _ => g.R)).symm.toAddEquiv
  coord_smul r x s := (α s.1).coord_smul r (x s.1) s.2

/-- Shape volume. -/
def vol (α : Shape g) : ℝ := ∑ᶠ s, g.mass (α.cell s)

theorem vol_nonneg (α : Shape g) : 0 ≤ α.vol := finsum_nonneg fun _ => g.mass_nonneg _

@[simp]
theorem vol_empty : (empty g).vol = 0 := by simp [vol, finsum_eq_sum_of_fintype]

@[simp]
theorem vol_prod (α β : Shape g) : (α.prod β).vol = α.vol + β.vol := by
  let := Fintype.ofFinite α.slot
  let := Fintype.ofFinite β.slot
  simp only [vol, finsum_eq_sum_of_fintype]
  exact Fintype.sum_sum_type _

@[simp]
theorem vol_pi {ι : Type} [Finite ι] (α : ι → Shape g) : (pi α).vol = ∑ᶠ i, (α i).vol := by
  let := Fintype.ofFinite ι
  let := fun i => Fintype.ofFinite (α i).slot
  simp only [vol, finsum_eq_sum_of_fintype]
  exact Fintype.sum_sigma _

variable {α β : Shape g}

theorem vol_eq (e : α.slot ≃ β.slot) (h : ∀ s, β.cell (e s) = α.cell s) : α.vol = β.vol :=
  (finsum_congr fun s => congrArg g.mass (h s).symm).trans
    (finsum_comp_equiv e (f := fun s => g.mass (β.cell s)))

/-- Relabeling slots gives a signal isomorphism. -/
def iso (e : α.slot ≃ β.slot) (h : ∀ s, β.cell (e s) = α.cell s) : α.Iso β where
  __ := (α.coord.trans (AddEquiv.arrowCongr e (AddEquiv.refl _))).trans β.coord.symm
  map_smul' := by
    intro r x
    apply β.coord.injective
    funext s
    obtain ⟨s, rfl⟩ := e.surjective s
    simp [coord_smul, h]

/-- Small normalized shapes. -/
structure Code (g : Grid) where
  n : ℕ
  cell : Fin n → g.C

def Code.shape (c : Code g) : Shape g := of g c.cell

def code (α : Shape g) : Code g := ⟨_, fun i => α.cell ((Finite.equivFin _).symm i)⟩

def codeIso (α : Shape g) : α.Iso α.code.shape := (iso (Finite.equivFin _).symm (fun _ => rfl)).symm

@[simp]
theorem vol_code (α : Shape g) : α.code.shape.vol = α.vol :=
  vol_eq (Finite.equivFin _).symm (fun _ => rfl)

/-- An injective signal map cannot decrease the number of slots at any cell. -/
theorem card_le (f : α.Hom β) (hf : Function.Injective f) (c : g.C)
    : Nat.card {s // α.cell s = c} ≤ Nat.card {s // β.cell s = c} := by
  classical
  let Values (δ : Shape g) := {s // δ.cell s = c} → g.R
  let read (δ : Shape g) (x : δ.Sig) : Values δ := fun s => δ.coord x s
  let extend (δ : Shape g) (v : Values δ) : δ.Sig :=
    δ.coord.symm fun s => if h : δ.cell s = c then v ⟨s, h⟩ else 0
  have recover (δ : Shape g) : Function.LeftInverse (read δ) (extend δ) := by
    intro v
    funext s
    simp [read, extend, s.property]

  -- Restriction followed by extension by zero is multiplication by the cell indicator.
  let r : g.𝕜 := fun d => if d = c then 1 else 0
  have project (δ : Shape g) (x : δ.Sig) : extend δ (read δ x) = r • x := by
    apply δ.coord.injective
    funext s
    simp [extend, read, coord_smul, r, ite_smul]

  let send (v : Values α) := read β (f (extend α v))
  have commute (v : Values α) : extend β (send v) = f (extend α v) := by
    unfold send
    rw [project, ← map_smul, ← project, recover α v]
  have inj : Function.Injective send := by
    intro v w h
    apply (recover α).injective
    apply hf
    rw [← commute, ← commute, h]
  apply (Nat.pow_le_pow_iff_right g.m_big).mp
  simpa only [Values, Grid.R, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card] using
    Nat.card_le_card_of_injective send inj

/-- Isomorphic shapes have the same number of slots of each color. -/
theorem relabel_of_iso (e : α.Iso β) : ∃ i : α.slot ≃ β.slot, ∀ s, β.cell (i s) = α.cell s := by
  have counts (c : g.C) : Nat.card {s // α.cell s = c} = Nat.card {s // β.cell s = c} :=
    le_antisymm (card_le e.toLinearMap e.injective c) (card_le e.symm.toLinearMap e.symm.injective c)
  exact ⟨_, Equiv.ofFiberEquiv_map fun c => (Finite.card_eq.mp (counts c)).some⟩

theorem vol_eq_of_iso (e : α.Iso β) : α.vol = β.vol := by
  obtain ⟨i, hi⟩ := relabel_of_iso e
  exact vol_eq i hi

end Shape
end OAI.NumberTheory.EllipticRank.Gems
