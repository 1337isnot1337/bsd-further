/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public meta import OAI.NumberTheory.RankCircuits.Cash.L.Mask
public meta import OAI.NumberTheory.RankCircuits.Cash.Search

/-!
Certificate construction and constraint database. Each variable is a monic
polynomial. Each (non-unit) constraint a union of boxes on signs of
a tuple of (not necessarily distinct) variables.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Lean Proof

@[inline]
def complD (d : Nat) : Nat := 7 ^^^ d

def topMask := 7

/-- LP-relevant sign fact, or none for diseq, ⊤. Returns kind and whether on minus. -/
def kind? : Nat → Option (Kind × Bool)
  | 1 => some (.gt, false)
  | 2 => some (.gt, true)
  | 4 => some (.eq, false)
  | 5 => some (.ge, false)
  | 6 => some (.ge, true)
  | _ => none

/-- Evidence of sign restriction D x d, dependencies by trail index. -/
structure Ev extends Cert where
  p : Vec
  d : Nat
deriving Inhabited

def dom (p : Vec) (d : Nat) : Build Expr := do ap ``D #[← vl p, mkRawNatLit d]

namespace Ev

/-- placeholder evidence, used in building certificates -/
def abstracted (p : Vec) (d : Nat) (x : Expr) (deps := 0) : Ev := ⟨⟨pure x, deps⟩, p, d⟩

def top (p : Vec) : Ev := ⟨{ pf := do ap ``topD #[← vl p] }, p, topMask⟩

def memo (k : Name) (a : Ev) : Ev := { a with pf := a.pf.memo k }

def ofFact (f : Fact) : Ev :=
  ⟨⟨do ap ``packD #[← vl f.p, kindExpr f.kind, ← f.pf], f.deps⟩, f.p, maskOf f.kind⟩

def neg (a : Ev) : Ev :=
  let p := -a.p
  {
    a with
    p
    d := swapD a.d
    pf := do ap ``negD #[← vl a.p, ← vl p, mkRawNatLit a.d, ← addOk a.p p, ← a.pf]
  }

/-- nonzero scaling -/
def scale (a : Ev) (r : Rat) : Ev :=
  let a := if r < 0 then a.neg else a
  let r := if r < 0 then -r else r
  if r == 1 then
    a
  else
    let p := Vec.scale r a.p
    {
      a with
      p
      pf := do
        let c := Vec.const r
        ap ``posScaleD #[
          ← vl a.p, ← vl p, ← vl c, mkRawNatLit a.d,
          ← (Fact.pos r).pf, ← mulOk a.p c, ← a.pf
        ]
    }

def fact? (a : Ev) : Option Fact := do
  let (k, flip) ← kind? a.d
  let a := if flip then a.neg else a
  some ⟨⟨a.p, k⟩, ⟨do ap ``unpackD #[← vl a.p, kindExpr k, ← a.pf], a.deps⟩⟩

def bot (a : Ev) : Cert := ⟨do ap ``botD #[← vl a.p, ← a.pf], a.deps⟩

def meet (a b : Ev) : Ev :=
  let d := a.d &&& b.d
  if d == a.d then
    a
  else if d == b.d then
    b
  else ⟨
    ⟨
      do
        ap ``intersect #[
          ← vl a.p, mkRawNatLit a.d, mkRawNatLit b.d,
          ← a.pf, ← b.pf
        ],
      a.deps ||| b.deps
    ⟩,
    a.p,
    d
  ⟩

def relax (a : Ev) (d : Nat) : Ev :=
  if d == a.d then
    a
  else {
    a with
    d
    pf := do ap ``weaken #[← vl a.p, mkRawNatLit a.d, mkRawNatLit d, rflTrue, ← a.pf]
  }

/-- Refute domain d (Cert proof of False given witness x). -/
def learn (p : Vec) (d : Nat) (x : Expr) (r : Cert) : Ev := ⟨
  ⟨
    do
      ap ``refute #[
        ← vl p, mkRawNatLit d,
        mkLambda `h .default (← dom p d) ((← r.pf).abstract #[x])
      ],
    r.deps
  ⟩,
  p,
  complD d
⟩

end Ev

/-! ### Boxes -/

/-- Row in table -/
structure Stub extends Row where
  id : Nat
deriving Inhabited

@[inline]
def Stub.allows (r : Stub) (d : Nat) : Nat := r.casesFor d

@[inline]
def Stub.pull (r : Stub) (cases : Nat) : Nat :=
  (if cases &&& r.p != 0 then 1 else 0) + (if cases &&& r.n != 0 then 2 else 0)
    + (if cases &&& r.z != 0 then 4 else 0)

/--
Union of boxes constraint. Possible cases are bits in full; inconsistency when
no case compatible with sign domains in all coords. Each row's union contained in full.
To use the inconsistent certificate we pass evidence with **nonempty** domains.
-/
structure Box where
  rs : Array Stub
  full : Nat
  /--
  Given evidence for domains obstructing all cases, proof of False.
  Proof may use any of the evidence.
  -/
  inconsistent : Array Ev → Build Expr
deriving Inhabited

def Box.conflict (b : Box) (hs : Array Ev) : Cert :=
  ⟨b.inconsistent hs, hs.foldl (fun d e => d ||| e.deps) 0⟩

/--
Make a clause: the listed (id, domain) restrictions cannot hold together.
The clause certificate converts input evidence on those domains to False.
-/
def nogood (ds : Array (Nat × Nat)) (conflict : Array Ev → Build Expr) : Box :=
  let full := (1 <<< ds.size) - 1
  let rs : Array Stub :=
    ds.mapIdx fun i (id, d) =>
      let missing := full ^^^ (1 <<< i)
      ⟨
        ⟨
          if d &&& 1 != 0 then missing else full,
          if d &&& 2 != 0 then missing else full,
          if d &&& 4 != 0 then missing else full
        ⟩,
        id
      ⟩
  ⟨
    rs,
    full,
    fun es =>
      -- To exclude case i, row i domain must be subset of listed
      conflict <| ds.zipWith (fun (_, d) e => e.relax d) es
  ⟩

structure DB where
  vars : Array Vec := #[]
  watch : Array (List Nat) := #[]
  ids : Std.HashMap Vec Nat := {}
  units : Array (Nat × Ev) := #[]
  boxes : Array Box := #[]
deriving Inhabited

def DB.append (s : DB) (b : Box) : DB :=
  let i := s.boxes.size
  let s := b.rs.foldl (fun s r => { s with watch := s.watch.modify r.id (i :: ·) }) s
  { s with boxes := s.boxes.push b }

abbrev Register := StateT DB Work

def pushBox (b : Box) : Register Unit := modify (·.append b)

structure Ref where
  id : Nat
  r : Rat -- requested variable is this multiple of the representative
deriving Inhabited

def Ref.turn (f : Ref) (d : Nat) : Nat := if f.r < 0 then swapD d else d

def Ref.stub (f : Ref) (t : Row) : Stub := ⟨if f.r < 0 then t.flip else t, f.id⟩

def monic (p : Vec) : Register Nat := do
  if let some i := (← get).ids[p]? then return i
  let i := (← get).vars.size
  modify fun s => {
    s with
    vars := s.vars.push p
    watch := s.watch.push []
    ids := s.ids.insert p i
  }
  return i

def intern (p : Vec) : Register Ref := do
  let (q, r) := p.monic
  return ⟨← monic q, r⟩

def addUnit (e : Ev) : Register Unit := do
  let a ← intern e.p
  modify fun s => { s with units := s.units.push (a.id, e.scale a.r.inv) }

def fact (f : Fact) : Register Unit := addUnit (.ofFact f)

/--
Forbid a simultaneous choice of signs on polynomials. Multiples of the same
monic polynomial restrict one sign, so intersect their domains after accounting
for the sign of each multiplier. An empty intersection needs no constraint.
-/
def registerNogood (restrictions : Array (Ref × Nat))
    (conflict : Array Ev → Build Expr) : Register Unit := do
  let mut pos : Std.HashMap Nat Nat := {}
  let mut ds : Array (Nat × Nat) := #[]
  let mut which := #[]
  for (r, mask) in restrictions do
    let d := r.turn mask
    let k := pos.getD r.id ds.size
    which := which.push (k, d, r.r)
    if k < ds.size then
      let common := d &&& ds[k]!.2
      if common == 0 then return
      ds := ds.set! k (r.id, common)
    else
      ds := ds.push (r.id, d)
      pos := pos.insert r.id k
  -- Recover each original restriction from the intersection in its row.
  pushBox <| nogood ds fun es =>
    conflict (which.map fun (k, d, scale) => (es[k]!.relax d).scale scale)

/-- Register a sign table on multiples of monic polynomials. Turn each row
to the monic sign for propagation, then scale the evidence back for the proof. -/
def registerTable (count : Nat) (rows : Array (Ref × Row)) (proof : Build Expr) :
    Register Unit := do
  let stubs := rows.map fun (r, row) => r.stub row
  pushBox ⟨stubs, (1 <<< count) - 1, fun es => do
    let es := es.zipWith (fun e col => e.scale col.1.r) rows
    let masks := es.map (fun e => mkRawNatLit e.d)
    return mkAppN (← proof) (masks ++ (← es.mapM (·.pf)) ++ #[rflTrue])⟩

/-- Register a product pair (IDs for monic nonconstant polynomials). -/
def product (i j : Nat) : Register Unit := do
  let x := (← get).vars[i]!
  let y := (← get).vars[j]!
  spend (1 + x.size * y.size)
  if i == j then fact (.sq x)
  let z := x * y
  let k ← intern z
  registerTable Product.patterns.length
    #[(⟨i, 1⟩, Product.left), (⟨j, 1⟩, Product.right), (k, Product.out)] do
      ap ``Product.conflict #[← vl x, ← vl y, ← vl z, ← mulOk x y]
