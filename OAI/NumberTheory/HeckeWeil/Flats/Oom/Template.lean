/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom.Peak

/-! Read affine clauses and their proofs from the arithmetic rule templates. -/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom

open Lean

meta section

structure Key where
  nat : Expr
  log : Bool
deriving BEq, Hashable, Inhabited

def Key.expr (k : Key) := mkApp (mkConst (if k.log then ``L else ``V)) k.nat

structure RawLit where
  strict : Bool
  const : Int
  vec : List (Key × Int)

structure Raw where
  lits : Array RawLit
  proof : Expr

def int? (e : Expr) : Option Int := do
  let neg := e.isAppOf ``Neg.neg
  let e := if neg then e.appArg! else e
  let e := if e.isAppOf ``Nat.cast then e.appArg! else e
  let i ← rawNum? e
  return if neg then -(i : Int) else i

def dot? : Expr → Option (Int × Expr × Expr)
  | .app (.app (.app _ k) x) t => return (← int? k, x, t)
  | _ => none

def lit? (h : Expr) : Option RawLit := do
  let .app (.app _ s) e := h
    | none
  let (c, _, t) ← dot? e
  let mut t := t
  let mut vec := []
  for _ in [:5] do
    if t.isConstOf ``dotZ then break
    let (k, .app f x, t') ← dot? t
      | none
    vec := ((⟨x, f.isConstOf ``L⟩ : Key), k) :: vec
    t := t'
  guard (t.isConstOf ``dotZ)
  return ⟨s.isConstOf ``true, c, vec.reverse⟩

def raw? (ty proof : Expr) : Option Raw := do
  let mut ty := ty
  let mut ls := #[]
  for _ in [:8] do
    let .forallE _ d b _ := ty
      | break
    ls := ls.push (← lit? d)
    ty := b
  guard (ty.isConstOf ``False)
  return ⟨ls, proof⟩

def raws? (ty proof : Expr) : Option (Array Raw) := do
  let mut ty := ty
  let mut proof := proof
  let mut cs := #[]
  for _ in [:8] do
    let .app (.app _ a) b := ty
      | break
    cs := cs.push (← raw? a (.proj ``And 0 proof))
    ty := b
    proof := .proj ``And 1 proof
  return cs.push (← raw? ty proof)

structure Tmpl where
  name : Name
  args : Array Expr

def templates (t : Tmpl) : MetaM (Array Raw) := do
  let mut ty := (← getConstInfo t.name).type
  for _ in t.args do
    ty := ty.bindingBody!
  ty := ty.instantiateRev t.args
  let proof := mkAppN (mkConst t.name) t.args
  let some cs := raws? ty proof
    | throwError "bad oom clause {t.name} : {ty}"
  return cs

end
end OAI.NumberTheory.HeckeWeil.Flats.Oom
