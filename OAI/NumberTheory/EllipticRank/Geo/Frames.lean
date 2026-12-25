/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Geo.Folio
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Frames
open Hue FW

abbrev Bit := ZMod 2
abbrev Strip := Fin 16 → Bit
abbrev Tape := Strip × Strip × Strip

def spot (i : Fin 16) (b : Bit) : Strip := fun j => if j = i then b else 0

def spread (g : Glyph) : Bit →+ Tape where
  toFun b := (spot g.1 b, spot g.2.1 b, spot g.2.2 b)
  map_zero' := by ext <;> simp [spot]
  map_add' := by intros; ext <;> simp [spot] <;> split_ifs <;> simp

def detect (g : Glyph) : Tape →+ Bit where
  toFun x := x.1 g.1 + x.2.1 g.2.1 + x.2.2 g.2.2
  map_zero' := by simp
  map_add' := by intros; simp; abel

theorem cross (g h : Glyph) (b) : detect g (spread h b) = (g.cross h : Bit) * b := by
  simp [detect, spread, spot, Glyph.cross, add_mul]

theorem detect_self (g : Glyph) (b) : detect g (spread g b) = b := by
  rw [cross, Glyph.cross_self, show ((3 : ℕ) : Bit) = 1 by decide, one_mul]

/-- Binary rank-one orthogonal projection onto the triple-indicator vector. -/
def redLight (g : Glyph) : Tape →+ Tape := (spread g).comp (detect g)

theorem red_idem (g : Glyph) (x : Tape) : redLight g (redLight g x) = redLight g x := by
  simp only [redLight, AddMonoidHom.comp_apply, detect_self]

theorem card_red (g : Glyph) : Nat.card (redLight g).range = 2 := by
  have inv : Function.LeftInverse (detect g) (spread g) := detect_self g
  rw [redLight, AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr inv.surjective,
    AddSubgroup.map_top]
  exact (Nat.card_range_of_injective inv.injective).trans (by
    rw [Nat.card_eq_fintype_card, ZMod.card])

theorem card_tape : Nat.card Tape = 2 ^ 48 := by
  simp only [Tape, Strip, Bit, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]
  norm_num

/-- Blue keeps exactly the kernel of the red projection for the same glyph. -/
def blueLight (g : Glyph) : Tape →+ Tape := AddMonoidHom.id _ - redLight g

theorem red_blue (g : Glyph) (x : Tape) : redLight g (blueLight g x) = 0 := by
  simp [blueLight, red_idem]

theorem blue_red (g : Glyph) (x : Tape) : blueLight g (redLight g x) = 0 := by
  simp [blueLight, red_idem]

theorem card_blue (g : Glyph) : Nat.card (blueLight g).range = 2 ^ 47 := by
  have eq : (blueLight g).range = (redLight g).ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact red_blue g y
    · intro hx
      change redLight g x = 0 at hx
      exact ⟨x, by simp [blueLight, hx]⟩
  rw [eq]
  have count := (redLight g).ker.card_mul_index
  rw [AddSubgroup.index_ker, card_red, card_tape] at count
  omega

theorem orth {g h : Glyph} (o : g.Orthogonal h) (x : Tape) :
    redLight g (redLight h x) = 0 := by
  have z : (g.cross h : Bit) = 0 := by
    rcases o with a | a <;> rw [a] <;> decide
  change spread g (detect g (spread h _)) = _
  rw [cross, z, zero_mul, map_zero]

/-- Projection on one shared row. Fog has only private bits. -/
def tapeLight (a : Block) : Tape →+ Tape :=
  match a.hue with
  | red | mark => redLight a.glyph
  | blue => blueLight a.glyph
  | fog => 0

theorem tape_idem (a : Block) (x : Tape) : tapeLight a (tapeLight a x) = tapeLight a x := by
  unfold tapeLight
  cases a.hue <;> simp [blueLight, red_idem]

theorem tape_apart {a b} (h : Block.Compat a b) (x : Tape) :
    tapeLight a (tapeLight b x) = 0 := by
  rcases a with ⟨i, g⟩
  rcases b with ⟨j, k⟩
  cases i <;> cases j <;> simp [Block.Compat, Compat] at h
    <;> simp_all [tapeLight, red_blue, blue_red]
  · exact orth h x
  · exact orth h x

variable (p : Stage)

/-- Each hue has its own catalyst bits. Mark also stores the bits beyond
the shared rows, and fog stores its entire payload here. -/
def privateBits : Hue → ℕ
  | red | blue => p.cat
  | mark => p.cat + (p.marker - p.w)
  | fog => p.cat + p.spec

abbrev PrivateRow (i : Hue) := Fin (privateBits p i) → Bit

abbrev Space := ((i : Hue) → PrivateRow p i) × (Fin p.w → Tape)

/-- A block sees one private row and the image of its projection on each shared row. -/
abbrev Digit (a : Block) := PrivateRow p a.hue × (Fin p.w → (tapeLight a).range)

theorem card_private (i) : Nat.card (PrivateRow p i) = 2 ^ privateBits p i := by
  simp [PrivateRow, Bit, Nat.card_eq_fintype_card]

theorem card_digit (a : Block) : Nat.card (Digit p a) = a.rank p := by
  have le : p.w ≤ p.marker := p.full_lo mark
  rw [Nat.card_prod, card_private, Nat.card_fun, Nat.card_fin]
  rcases a with ⟨i, g⟩
  cases i <;> simp only [privateBits, tapeLight, card_red, card_blue, Block.rank,
    Stage.full, Stage.width, AddMonoidHom.range_zero, AddSubgroup.card_bot,
    one_pow, mul_one, ← pow_mul, ← pow_add]
  congr 1
  omega

theorem space_card : Fintype.card (Space p) = p.blank.lanes := by
  have le : p.w ≤ p.marker := p.full_lo mark
  have hues : (Finset.univ : Finset Hue) = {red, blue, mark, fog} := rfl
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_pi, hues, Nat.card_fun,
    Nat.card_fin, card_tape]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [card_private, privateBits, Shape.lanes, Shape.bits, Hue.sum, Stage.blank,
    Stage.full, ← pow_mul, ← pow_add]
  apply congrArg (fun n : ℕ => (2 : ℕ) ^ n)
  omega

end Frames
end OAI.NumberTheory.EllipticRank.Geo
