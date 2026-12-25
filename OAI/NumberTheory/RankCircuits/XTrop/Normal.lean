/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.Operations
public import OAI.NumberTheory.RankCircuits.Cash.ParseLemmas
public meta import OAI.NumberTheory.RankCircuits.Trop.Dag
public meta import OAI.NumberTheory.RankCircuits.Cash.Build

/-!
Realize variables of a Trop problem as sparse polynomials.
The linear-image argument needs no monomial indexing proof:
use Cash's Vec polynomial representation and cached addition and
multiplication certifiers on the actual expressions. For powers, apply
Cash's squaring and successor rules directly to the original base.
-/

set_option autoImplicit true

namespace OAI.NumberTheory.RankCircuits.Tropic.X

@[expose] public section

namespace NF

open Cash.Proof

variable (k : Kit)

abbrev setup : Setup k.K := ⟨k.field, k.order, k.strict⟩

attribute [local instance] setup

theorem add (x y z a b c : k.K) (eq : x + y = z) (hx : x = a) (hy : y = b) (h : AddOK a b c)
    : z = c :=
  eq.symm.trans (normAdd x y a b c hx hy h)

theorem sub (x y z a b c : k.K) (eq : z + y = x) (hx : x = a) (hy : y = b) (h : AddOK c b a)
    : z = c := by
  apply add_right_cancel (b := y)
  rw [eq, hx, hy]
  exact Eq.symm h

theorem mul (x y z a b c : k.K) (eq : x * y = z) (hx : x = a) (hy : y = b) (h : MulOK a b c)
    : z = c :=
  eq.symm.trans (normMul x y a b c hx hy h)

/-- Cash checks `(n + 1) * val q = m`. Cancel the positive denominator
to identify the scaled expression with the polynomial product. -/
theorem scale (x y a b : k.K) (n m : Nat) (q : Q)
    (check : okMul ⟨n + 1, 0, 0⟩ q ⟨m, 0, 0⟩ = true)
    (eq : (n + 1) • y = m • x) (hx : x = a) (h : MulOK (leaf q eps) a b) :
    y = b := by
  have coeff : ((n + 1 : Nat) : k.K) * val q = m := by
    simpa only [val, Nat.cast_zero, sub_zero, zero_add, div_one] using
      (mul_ok (K := k.K) _ _ _ check)
  have hn : ((n + 1 : Nat) : k.K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  apply mul_left_cancel₀ hn
  rw [nsmul_eq_mul, nsmul_eq_mul, hx] at eq
  unfold MulOK leaf eps at h
  rw [eq, ← h, mul_one, ← mul_assoc, coeff]

theorem scaleZero (x y : k.K) (n : Nat) (eq : (n + 1) • y = (0 : Nat) • x) : y = 0 := by
  simp only [nsmul_eq_mul, Nat.cast_zero, zero_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

end NF
end

public meta section

open Lean
open Cash (Vec Build vl)
open Cash.Proof

structure Form where
  v : Var
  poly : Vec
  /-- v.e = interpretation of poly -/
  eq : Build Expr
  degree : Nat
  width : Nat
deriving Inhabited

structure Atlas where
  forms : Array Form
  atoms : Array Expr
deriving Inhabited

namespace Form

private def widthOf (p : Vec) : Nat :=
  p.fold (fun m _ r => max m (max r.num.natAbs.log2 r.den.log2)) 0

def fits (x : Form) : Bool := x.width ≤ 8192 && x.degree ≤ 500000000

private def binary
    (f : FieldCtx) (name : Name) (v : Var) (x y : Form) (h : Expr) (p : Vec) (d : Nat)
    (pf : Build Expr)
    : Form :=
  let eq := do
    return mkAppN (f.fn name) #[
      x.v.e, y.v.e, v.e, ← vl x.poly, ← vl y.poly, ← vl p,
      h, ← x.eq, ← y.eq, ← pf
    ]
  ⟨v, p, eq, d, widthOf p⟩

def add (f : FieldCtx) (v : Var) (x y : Form) (h : Expr) : Form :=
  binary f ``NF.add v x y h (x.poly + y.poly) (max x.degree y.degree) (Cash.addOk x.poly y.poly)

def sub (f : FieldCtx) (v : Var) (x y : Form) (h : Expr) : Form :=
  let p := x.poly + -y.poly
  binary f ``NF.sub v x y h p (max x.degree y.degree) (Cash.addOk p y.poly)

def canMul (x y : Form) : Bool := x.poly.size * y.poly.size ≤ 128

def mul (f : FieldCtx) (v : Var) (x y : Form) (h : Expr) : Form :=
  binary f ``NF.mul v x y h (x.poly * y.poly) (x.degree + y.degree) (Cash.mulOk x.poly y.poly)

def scale (f : FieldCtx) (v : Var) (x : Form) (n m : Nat) (h : Expr) : Form :=
  let n' := mkRawNatLit (n - 1)
  if m == 0 then
    ⟨v, 0, pure (mkApp4 (f.fn ``NF.scaleZero) x.v.e v.e n' h), 0, 0⟩
  else
    let r : Rat := m / (n : Rat)
    let p := Vec.scale r x.poly
    let eq := do
      return mkAppN (f.fn ``NF.scale) #[
        x.v.e, v.e, ← vl x.poly, ← vl p,
        n', mkRawNatLit m, Cash.coeffExpr r,
        Cash.rflTrue, h, ← x.eq, ← Cash.mulOk (.const r) x.poly
      ]
    ⟨v, p, eq, x.degree, widthOf p⟩

/-- Compute the polynomial and a proof that it represents `x.v.e ^ n`. -/
private partial def power (x : Form) (n : Nat) : Vec × Build Expr :=
  if n == 0 then
    (1, Cash.ap ``normPowZero #[x.v.e])
  else if n == 1 then
    (x.poly, do Cash.ap ``normPowOne #[x.v.e, ← vl x.poly, ← x.eq])
  else
    let m := n / 2
    let (u, hu) := power x m
    let sq := u * u
    let hs : Build Expr := do
      Cash.ap ``powDouble #[x.v.e, mkRawNatLit m, ← vl u, ← vl sq, ← hu, ← Cash.mulOk u u]
    if n % 2 == 0 then
      (sq, hs)
    else
      let p := sq * x.poly
      let hp : Build Expr := do
        Cash.ap ``powSucc #[x.v.e, mkRawNatLit (m + m), ← vl sq, ← vl x.poly, ← vl p,
          ← hs, ← x.eq, ← Cash.mulOk sq x.poly]
      (p, hp)

def pow? (v : Var) (x : Form) (n : Nat) (h : Expr) : Option Form := do
  guard (x.poly.size ≤ 1 && n ≤ 500000000 && n * x.degree ≤ 500000000 && n * x.width ≤ 4096)
  let (p, pf) := power x n
  let eq := do
    let term ← Cash.ap ``powTerm #[x.v.e, mkRawNatLit n]
    Cash.ap ``aliasBetween #[term, v.e, ← vl p, h, ← pf]
  return ⟨v, p, eq, x.degree * n, widthOf p⟩

def memo (x : Form) : Form := { x with eq := x.eq.memo (.num `xtrop.form x.v.idx) }

end Form

structure Sheet where
  p : Problem
  recipes : Std.HashMap Nat Dag.Recipe

namespace Atlas

def push (a : Atlas) (x : Form) : Atlas := { a with forms := a.forms.push x.memo }

def pushAtom (a : Atlas) (v : Var) : Atlas :=
  let x : Form := ⟨v, Vec.var (Cash.Key.atom a.atoms.size), Cash.ap ``normAtom #[v.e], 1, 0⟩
  { forms := a.forms.push x, atoms := a.atoms.push v.e }

private def step (a : Atlas) (f : FieldCtx) (v : Var) (r : Dag.Recipe) : Option Form := do
  let get (x : Var) := a.forms[x.idx]!
  match r with
  | .add x y h => return Form.add f v (get x) (get y) h
  | .sub x y h => return Form.sub f v (get x) (get y) h
  | .mul x y h => if (get x).canMul (get y) then return Form.mul f v (get x) (get y) h else none
  | .scale x n m h => return Form.scale f v (get x) n m h

def init (s : Sheet) : CoreM Atlas := do
  if s.p.vars.size > 5000 then throwError "xtrop: too many terms"
  let f := s.p.f
  let z : Form := ⟨s.p.zero, 0, pure (f.rfl s.p.zero.e), 0, 0⟩
  let o : Form := ⟨s.p.one, 1, Cash.ap ``normOne, 0, 0⟩
  let mut a : Atlas := ⟨#[z, o], #[]⟩
  let mut powers : Std.HashMap Nat (Var × Nat × Expr) := {}
  for r in s.p.mag do
    if let .eq (.pow x v n h) := r then powers := powers.insert v.idx (x, n, h)
  -- Pool the allowance of 512 monomials per input term. A large sum should
  -- keep its linear relation when its summands used only a few monomials.
  let mut spare := 0
  for v in s.p.vars[2:] do
    let form :=
      if let some r := s.recipes[v.idx]? then a.step f v r
      else if let some (x, n, h) := powers[v.idx]? then Form.pow? v a.forms[x.idx]! n h
      else none
    if let some x := form then
      if x.fits && x.poly.size ≤ spare + 512 then
        spare := spare + 512 - x.poly.size
        a := a.push x
        continue
    spare := spare + 511
    a := a.pushAtom v
  return a

end Atlas

/-- Access reconstruction cache from existing CDCL builder. -/
structure ProofCache where
  world : Cash.World
  ref : IO.Ref Cash.Cache

def ProofCache.eval (pc : ProofCache) (go : Build α) : Builder α := do
  pc.ref.modifyGet (go pc.world)

def Atlas.newCache (a : Atlas) (f : FieldCtx) : CoreM ProofCache := do
  return ⟨⟨⟨f.u, f.type, f.fn ``NF.setup⟩, a.atoms⟩, ← IO.mkRef {}⟩

end
end OAI.NumberTheory.RankCircuits.Tropic.X
