/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Cash.L.Mask

/-!
# Logarithm properties
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Proof

attribute [local instance] Setup.f Setup.o

universe u

variable {K : Type u} [Setup K]
local instance : IsStrictOrderedRing K := Setup.h

/--
The log theory used by the solver; in particular, real-log convention
at negative arguments and zero. Exp, powers etc are handled by log
rules during parsing.
-/
class Law (K : Type u) [Field K] [LinearOrder K] where
  log : K → K
  zero : log 0 = 0
  one : log 1 = 0
  neg : ∀ x, log (-x) = log x
  strict : ∀ x y, 0 < x → x < y → log x < log y
  prod : ∀ x y, x ≠ 0 → y ≠ 0 → log (x * y) = log x + log y
  tangent : ∀ x, 0 < x → x ≠ 1 → log x < x - 1
  two : 69314718 / 100000000 < log 2 ∧ log 2 < 69314719 / 100000000

variable [Law K]
open Law (log)

def Link (x l : K) := log x = l

noncomputable def Lg (x : K) := log x

theorem linkZero : Link z (z : K) := Law.zero
theorem linkOne : Link (leaf ⟨1, 0, 0⟩ eps) (z : K) := by rw [← normOne]; exact Law.one

theorem linkNeg (x y l : K) (h : Link x l) (e : AddOK x y z) : Link y l := by
  unfold Link
  rw [← neg_eq_of_add_eq_zero_right e, Law.neg]
  exact h

theorem linkAtom (x : K) : Link x (leaf ⟨1, 0, 0⟩ (pre (Lg x) 1 eps)) := normAtom (Lg x)

theorem linkGiven (a x l : K) (h : a = x) (e : log a = l) : Link x l := h ▸ e

def Diff (a b d : K) := AddOK d b a

omit [Law K] in
theorem diffEq {a b d : K} (h : Diff a b d) : d = a - b := eq_sub_of_add_eq h

omit [Law K] in
/-- A comparison of the endpoints certifies the sign of their recorded difference. -/
theorem Diff.holds {a b d : K} (e : Diff a b d) {k : Kind} (h : cmp k b a) : Holds k d :=
  certify k b a d (diffEq e).symm h

theorem linkSame (x l m d : K) (h : Link x l) (g : Link x m) (e : Diff l m d) : Holds .eq d :=
  e.holds (Eq.trans (Eq.symm g) h)

/-- A nonzero product suffices to apply the logarithm law to both factors. -/
theorem logMul {x y t : K} (h : MulOK x y t) (ht : t ≠ 0) : log t = log x + log y := by
  unfold MulOK at h
  subst t
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp ht
  exact Law.prod x y hx hy

theorem prodLinked
    (x y t l m n s d : K) (hx : Link x l) (hy : Link y m) (ht : Link t n) (h : MulOK x y t)
    (e : AddOK l m s) (ed : Diff n s d)
    : Holds .eq t ∨ Holds .eq d := by
  apply or_iff_not_imp_left.mpr
  intro ne
  refine linkSame t n s d ht ?_ ed
  rw [← e, ← hx, ← hy]
  exact logMul h ne

theorem log_pow (x : K) (n : Nat) : log (x ^ n) = n * log x := by
  induction n with
  | zero => rw [pow_zero, Law.one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · rw [zero_pow (Nat.succ_ne_zero n), Law.zero, mul_zero]
    rw [pow_succ, Law.prod _ _ (pow_ne_zero n hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

/-- Unconditional for squaring. -/
theorem sqLinked
    (x t l n s d : K)
    (hx : Link x l) (ht : Link t n) (h : MulOK x x t) (e : AddOK l l s) (ed : Diff n s d)
    : Holds .eq d := by
  refine linkSame t n s d ht ?_ ed
  rw [← h, ← e, ← hx, ← pow_two]
  unfold Link
  rw [log_pow, Nat.cast_ofNat, two_mul]

theorem atZero (x l : K) (h : Link x l) (a : D x 4) (b : D l 3) : False := by
  have e : x = 0 := unpackD x .eq a
  apply unpackNot l .eq b
  rw [← h, e]
  exact Law.zero

namespace OrderBox

/-- When x and y have the same nonzero sign s, the sign of log x - log y
is the sign of x * (x - y). Equality gives two zero differences. -/
def sameSign (s : Nat) : List (Nat × Nat × Nat × Nat) :=
  (Product.nonzeroSigns s).map (fun (x, d, e) => (x, x, d, e)) ++
    [(s, s, signRow.z, signRow.z)]

/-- Signs of x, y, x - y and log x - log y. When x and y straddle zero
and at least one is nonzero, we leave the log difference unrestricted. -/
def patterns : List (Nat × Nat × Nat × Nat) :=
  let ⟨pos, neg, zeroMask⟩ := signRow
  let any := pos ||| neg ||| zeroMask
  sameSign pos ++ sameSign neg ++
    [(pos, neg ||| zeroMask, pos, any), (neg ||| zeroMask, pos, neg, any),
     (neg, pos ||| zeroMask, neg, any), (pos ||| zeroMask, neg, pos, any),
     (zeroMask, zeroMask, zeroMask, zeroMask)]

def xRow : Row := Row.ofCases patterns (·.1)
def yRow : Row := Row.ofCases patterns (·.2.1)
def dRow : Row := Row.ofCases patterns (·.2.2.1)
def eRow : Row := Row.ofCases patterns (·.2.2.2)

theorem sat (x y : K)
    : xRow.obs x &&& yRow.obs y &&& dRow.obs (x - y) &&& eRow.obs (log x - log y) ≠ 0 := by
  -- Log reverses strict order on the negative half-line.
  have negStrict (a b : K) (hb : b < 0) (h : a < b) : log b < log a := by
    simpa only [Law.neg] using Law.strict (-b) (-a) (neg_pos.mpr hb) (neg_lt_neg h)
  simp +ground only [Row.obs, sub_pos, sub_neg]
  grind only [Law.strict]

theorem conflict
    (x l y m d e : K) (hx : Link x l) (hy : Link y m) (hd : Diff x y d) (he : Diff l m e)
    (i j a b : Nat) (p : D x i) (q : D y j) (u : D d a) (v : D e b)
    (g : (xRow.casesFor i &&& yRow.casesFor j &&& dRow.casesFor a &&& eRow.casesFor b) == 0)
    : False := by
  rw [diffEq hd] at u
  rw [diffEq he] at v
  unfold Link at *
  subst l
  subst m
  exact Row.done (sat x y)
    (Row.step
      (Row.step (Row.step (xRow.obsBelow _ _ p) (yRow.obsBelow _ _ q)) (dRow.obsBelow _ _ u))
      (eRow.obsBelow _ _ v))
    g

end OrderBox

noncomputable def oneK : K := leaf ⟨1, 0, 0⟩ eps

/-- For positive x, the gap (x - 1) - log x is positive except at x = 1,
where both the gap and x - 1 vanish. -/
theorem tangentCases {x l d e : K} (h : Link x l) (hd : Diff x oneK d)
    (he : Diff d l e) (xp : 0 < x) : 0 < e ∨ (d = 0 ∧ e = 0) := by
  rw [diffEq he, diffEq hd, oneK, ← normOne, ← h]
  rcases eq_or_ne x 1 with rfl | ne
  · right
    simp [Law.one]
  exact Or.inl (sub_pos.mpr (Law.tangent x xp ne))

namespace TangentBox

/-- Signs of x, d = x - 1 and e = d - log x. For x ≤ 0 the tangent
bound imposes no restriction. For x > 0 either e > 0 or d = e = 0. -/
def patterns : List (Nat × Nat × Nat) :=
  let ⟨pos, neg, zeroMask⟩ := signRow
  let any := pos ||| neg ||| zeroMask
  [(neg ||| zeroMask, any, any), (pos, any, pos), (pos, zeroMask, zeroMask)]

def xRow : Row := Row.ofCases patterns (·.1)
def dRow : Row := Row.ofCases patterns (·.2.1)
def eRow : Row := Row.ofCases patterns (·.2.2)

theorem conflict
    (x l d e : K) (h : Link x l) (hd : Diff x oneK d) (he : Diff d l e)
    (i j k : Nat) (p : D x i) (q : D d j) (r : D e k)
    (g : (xRow.casesFor i &&& dRow.casesFor j &&& eRow.casesFor k) == 0) : False := by
  have sat : xRow.obs x &&& dRow.obs d &&& eRow.obs e ≠ 0 := by
    have bound := tangentCases h hd he
    simp +ground only [Row.obs]
    grind only
  exact Row.done sat
    (Row.step (Row.step (xRow.obsBelow _ _ p) (dRow.obsBelow _ _ q)) (eRow.obsBelow _ _ r)) g

end TangentBox
