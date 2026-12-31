/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom.Peak

/-!
# Preparing clauses as input for the FM solver

Read off the short clauses from lemma applications (Arithmetic).
Given a variable order, sort each row with the merge from FM and prepare the initial clauses.
-/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats.Oom

namespace Order

theorem restore (b : Bool) (c : ℤ) (x y : ℝ) (e : x = y)
    : Miss b (dot c dotU y) → Miss b (dot c dotU x) := by
  rw [e]; exact id

end Order

open Lean FM

meta section

/-- Sort a row by merging in its terms one at a time, starting from the last. -/
def sort (l : Vec) : Vec :=
  l.foldr (fun (x, k) t => if k == 0 then t else combineVec [(x, k)] t 1 1) []

def sortProof (v : Vars) : Vec → Expr
  | [] => reflOf ``Real (mkConst ``dotZ)
  | (x, k) :: r =>
    let t := sort r
    let h := sortProof v r
    if k == 0 then
      mkApp4 (mkConst ``dot_drop) v[x]!.expr (vecExpr v r) (vecExpr v t) h
    else
      let f := fuseVec v [(x, k)] t 1 1 1
      mkApp7 (mkConst ``dot_insert) (enc k) v[x]!.expr (vecExpr v r) (vecExpr v t) f.r h f.pf

def prepare (v : Vars) (raw : Array Lit) (proof : Expr) : Clause :=
  let lits := raw.map fun p => { p with vec := sort p.vec }
  ⟨
    lits,
    Thunk.mk fun _ =>
      if raw == lits then
        proof
      else
        let args :=
          Array.ofFn fun i : Fin raw.size =>
            let p := raw[i]
            let l := lits[i.val]!.vec
            let m := mkBVar (raw.size - 1 - i.val)
            if p.vec == l then
              m
            else
              mkApp6 (mkConst ``Order.restore) (toExpr p.strict) (enc p.const) (vecExpr v p.vec)
                (vecExpr v l) (sortProof v p.vec) m
        bindMiss v true lits (mkAppN proof args),
    false
  ⟩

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

def compile (v : Vars) (idx : Key → Nat) (r : Raw) : Clause :=
  let ls := r.lits.map fun p => (⟨p.strict, p.const, p.vec.map fun (x, k) => (idx x, k)⟩ : Lit)
  prepare v ls r.proof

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
