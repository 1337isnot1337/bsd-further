/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Cash.ParseLemmas

/-!
# Three-way sign domains (for lcash)

Represent restrictions as 3-bit masks. Also operations for certifying
propagation through finite relations presented as unions of boxes.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Cash.L

open Proof

attribute [local instance] Setup.f Setup.o

universe u

variable {K : Type u} [Setup K]
local instance : IsStrictOrderedRing K := Setup.h

/-- One entry per sign. In a constraint each entry is the bitset of allowed cases. -/
structure Row where
  p : Nat
  n : Nat
  z : Nat
deriving Inhabited

/-- Select the entry for the exact sign, both for rational models and for proofs. -/
@[inline]
def Row.obs {α : Type*} [Zero α] [LinearOrder α] (r : Row) (x : α) : Nat :=
  if 0 < x then
    r.p
  else if x < 0 then
    r.n
  else
    r.z

/-- Sign index (positive/negative/zero). -/
noncomputable def sn (x : K) : Nat := Row.obs ⟨0, 1, 2⟩ x

def D (x : K) (d : Nat) : Prop := d.testBit (sn x) = true

def subMask (a b : Nat) : Bool := a &&& b == a

theorem subMask_bit {a b : Nat} (h : subMask a b) (i : Nat) (ha : a.testBit i) : b.testBit i := by
  have e := congrArg (·.testBit i) (eq_of_beq h)
  simpa [ha] using e

theorem weaken (x : K) (a b : Nat) (h : subMask a b) (ha : D x a) : D x b := subMask_bit h _ ha

theorem topD (x : K) : D x 7 := by
  unfold D sn Row.obs
  split_ifs <;> rfl

theorem botD (x : K) (h : D x 0) : False := by simp [D] at h

theorem intersect (x : K) (a b : Nat) (ha : D x a) (hb : D x b) : D x (a &&& b) := by
  unfold D at *
  simp [ha, hb]

theorem complD_iff (x : K) (a : Nat) : D x (7 ^^^ a) ↔ ¬ D x a := by
  have t := topD x
  unfold D at *
  simp [t]

theorem refute (x : K) (a : Nat) (h : D x a → False) : D x (7 ^^^ a) :=
  (complD_iff x a).2 h

def maskOf : Kind → Nat
  | .eq => 4
  | .gt => 1
  | .ge => 5

theorem holds_mask (k : Kind) (x : K) : Holds k x ↔ D x (maskOf k) := by
  unfold D sn Row.obs
  rcases lt_trichotomy 0 x with p | e | n
  · cases k <;> simp [maskOf, Holds, p, p.le, ne_of_gt p]
  · subst x
    cases k <;> simp [maskOf, Holds] <;> rfl
  · cases k <;> simp [maskOf, Holds, n, not_lt_of_gt n, not_le_of_gt n, ne_of_lt n] <;> rfl

theorem unpackD (x : K) (k : Kind) (h : D x (maskOf k)) : Holds k x := (holds_mask k x).2 h
theorem packD (x : K) (k : Kind) (h : Holds k x) : D x (maskOf k) := (holds_mask k x).1 h

theorem unpackNot (x : K) (k : Kind) (h : D x (7 ^^^ maskOf k)) : ¬ Holds k x := by
  rw [holds_mask]
  exact (complD_iff x _).1 h

theorem posScaleD (x y c : K) (d : Nat) (p : Holds .gt c) (e : MulOK x c y) (h : D x d)
    : D y d := by
  change 0 < c at p
  unfold D sn Row.obs at *
  unfold MulOK at e
  subst y
  have g : x * c < 0 ↔ x < 0 := by simpa using (mul_lt_mul_iff_of_pos_right p (b := x) (c := 0))
  simpa [mul_pos_iff_of_pos_right p, g] using h

namespace Row

/-- Cases not ruled out by sign domain d. -/
@[inline]
def casesFor (r : Row) (d : Nat) :=
  (if d.testBit 0 then r.p else 0) ||| (if d.testBit 1 then r.n else 0)
    ||| (if d.testBit 2 then r.z else 0)

def Below (a b : Nat) : Prop := ∀ i, a.testBit i → b.testBit i

theorem obsBelow (r : Row) (x : K) (d : Nat) (h : D x d) : Below (obs r x) (casesFor r d) := by
  simp only [D, sn, Row.obs] at h
  unfold obs
  intro i hi
  split_ifs at h hi <;> simp only [casesFor, h, ↓ reduceIte, Nat.testBit_or, hi] <;> simp

theorem step {a b c d} (h : Below a b) (g : Below c d) : Below (a &&& c) (b &&& d) := by
  intro i
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact fun ⟨e, f⟩ => ⟨h i e, g i f⟩

theorem done {a b} (hne : a ≠ 0) (h : Below a b) (k : b == 0) : False := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
  simpa [eq_of_beq k] using h i hi

end Row

/-- Negating the input exchanges the positive and negative entries. -/
def Row.flip (r : Row) : Row := ⟨r.n, r.p, r.z⟩

theorem Row.obs_neg (r : Row) (x : K) : r.obs (-x) = r.flip.obs x := by
  simp only [Row.obs, Row.flip, neg_pos, neg_lt_zero]
  grind only

/-- The singleton mask for each sign. -/
def signRow : Row := ⟨1, 2, 4⟩

/-- Swap the positive and negative bits in a mask. -/
@[inline]
def swapD (d : Nat) : Nat := signRow.flip.casesFor d

theorem negD (x y : K) (d : Nat) (e : AddOK x y z) (h : D x d) : D y (swapD d) := by
  rw [← neg_eq_of_add_eq_zero_right e]
  apply signRow.flip.obsBelow x d h (sn (-x))
  rw [← Row.obs_neg]
  unfold signRow sn Row.obs
  split_ifs
  all_goals rfl

/-- Transpose a list of sign patterns into one row of the solver's table.
Bit i in each entry records whether pattern i permits that sign in this coordinate. -/
def Row.ofCases {α : Type} (patterns : List α) (coord : α → Nat) : Row :=
  let bits (sign : Nat) := patterns.foldr (fun c rest =>
    2 * rest + ((coord c).testBit sign).toNat) 0
  ⟨bits 0, bits 1, bits 2⟩

namespace Product

/-- For a fixed nonzero sign s, a positive factor preserves s and a negative one flips it. -/
def nonzeroSigns (s : Nat) : List (Nat × Nat × Nat) :=
  [(s, signRow.p, s), (s, signRow.n, swapD s)]

/-- Signs of x, y and x * y. A zero factor leaves the other sign unrestricted. -/
def patterns : List (Nat × Nat × Nat) :=
  let ⟨pos, neg, zeroMask⟩ := signRow
  let any := pos ||| neg ||| zeroMask
  [(zeroMask, any, zeroMask), (any, zeroMask, zeroMask)] ++ nonzeroSigns pos ++ nonzeroSigns neg

def left : Row := Row.ofCases patterns (·.1)
def right : Row := Row.ofCases patterns (·.2.1)
def out : Row := Row.ofCases patterns (·.2.2)

theorem sat (x y : K) : left.obs x &&& right.obs y &&& out.obs (x * y) ≠ 0 := by
  simp +ground only [Row.obs, mul_pos_iff, mul_neg_iff]
  grind only

theorem conflict
    (x y t : K) (e : MulOK x y t)
    (a b c : Nat) (p : D x a) (q : D y b) (r : D t c)
    (g : (left.casesFor a &&& right.casesFor b &&& out.casesFor c) == 0)
    : False := by
  unfold MulOK at e
  subst t
  exact Row.done (sat x y)
    (Row.step (Row.step (left.obsBelow _ _ p) (right.obsBelow _ _ q)) (out.obsBelow _ _ r)) g

end Product

theorem orClash
    (x y : K) (j k : Kind)
    (h : Holds j x ∨ Holds k y) (a : D x (7 ^^^ maskOf j)) (b : D y (7 ^^^ maskOf k))
    : False :=
  h.elim (unpackNot x j a) (unpackNot y k b)
