/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public meta import OAI.NumberTheory.RankCircuits.Trop.Problem

/-!
Turn a linear dependency found by the `mist` search into a certified clause.
-/

public meta section

namespace OAI.NumberTheory.RankCircuits.Tropic.Linear

open Lean

def init (p : Problem) : Table :=
  p.lin.foldl (init := Table.init p.vars.size) (fun t r => t.push r.row)

/--
A tableau row exhibiting a linear dependency incompatible with
the candidate's signs/magnitudes.
-/
structure Witness where
  signed : Bool
  target : Nat × Int
  row : Row

private def zeroCert (row : LinearRow) : Builder Cert := do
  let c ← read
  match row with
  | .zero x pr =>
    let a ← locate x.e
    return ⟨a.code, mkApp (a.useAt (c.withBasis ``Lin.rz)) pr⟩
  | .eq x y pr =>
    let a ← locate x.e
    let b ← locate y.e
    let th := c.withBasis ``Lin.req |> a.useAt |> b.useAt
    return ⟨a.code.plus b.code.swap, mkApp th pr⟩
  | .add x y z pr =>
    let a ← locate x.e
    let b ← locate y.e
    let d ← locate z.e
    let th := c.withBasis ``Lin.radd |> a.useAt |> b.useAt |> d.useAt
    return ⟨(a.code.plus b.code).plus d.code.swap, mkApp th pr⟩
  | .scale x y n m pr =>
    let a ← locate x.e
    let b ← locate y.e
    let th := c.withBasis ``Lin.rscale |> a.useAt |> b.useAt
    let code := (a.code.times n).plus (b.code.times m).swap
    return ⟨code, mkApp3 th (mkRawNatLit n) (mkRawNatLit m) pr⟩

private inductive Via where
  | good
  | small
  | promo

private structure Term where
  coeff : Int
  x : Var
  via : Via

private structure Recipe where
  signed : Bool
  t : Var
  coeff : Int
  rows : Array (LinearRow × Int)
  terms : Array Term

private def prove (r : Recipe) (hyps : Array Expr) : Builder Expr := do
  let c ← read
  let zeros ←
    r.rows.mapM fun (row, k) => do
      let z ← zeroCert row
      -- Subtract participating equations with coefficients given by slacks.
      let z := if 0 < k then z.neg (c.withBasis ``Lin.rzNeg) else z
      return z.times (c.withBasis ``Lin.rzTimes) k.natAbs
  let z := (Cert.fold? (c.withBasis ``Lin.rzPlus) zeros).get!
  let th n := mkApp2 (c.withBasis n) (atomBool r.signed) r.t.e
  let mut parts := #[{ z with proof := z.args (th ``Lin.ofZero) }]
  for term in r.terms, hyp in hyps do
    let a ← locate term.x.e
    let m : Bool := term.coeff < 0
    let rule :=
      match term.via with
      | .good => th ``Lin.ofGood
      | .small => th ``Lin.ofSmall
      | .promo => mkApp (c.withBasis ``Lin.ofNotPromo) r.t.e
    let cert : Cert := ⟨a.code.signed m, mkApp (a.useAt (mkApp rule (atomBool m))) hyp⟩
    parts := parts.push (cert.times (th ``Lin.times) term.coeff.natAbs)
  let d := (Cert.fold? (th ``Lin.plus) parts).get!
  let target ← locate r.t.e
  let minus : Bool := 0 < r.coeff
  let times := (target.code.signed minus).times r.coeff.natAbs
  let check ← (d.code.plus times.swap).check
  let rule := mkApp (th ``Lin.finish) (atomBool minus) |> target.toCert.args |> d.args
  return mkApp3 rule (mkRawNatLit (r.coeff.natAbs - 1)) check hyps.back!

open Input in
private def termHyp (signed : Bool) (t x : Var) (m : Bool) : M (Via × Lit) := do
  let good := x.good signed m
  if (← get).sat.holds good then return (.good, good)
  if !signed || (← get).sat.holds (x.weak (!m)) then
    return (.small, (← cmp (← get).unitScale t x).flip)
  else
    return (.promo, (← promo m t x).flip)

/--
Assert the clause. Unless already unit/conflicting, decide to promote
the first available term (revisable by CDCL).
-/
def assertWitness (w : Witness) : Input.M Unit := do
  let t := (← get).vars[w.target.1]!
  let mut prem := #[]
  let mut terms := #[]
  let mut rows := #[]
  for (i, k) in w.row do
    if i == t.idx then continue
    if i < (← get).vars.size then
      let x := (← get).vars[i]!
      let (via, hyp) ← termHyp w.signed t x (k < 0)
      prem := prem.push hyp
      terms := terms.push { x, coeff := k, via }
    else
      rows := rows.push ((← get).lin[i - (← get).vars.size]!, k)
  prem := prem.push (t.good w.signed (0 < w.target.2)).flip
  let recipe : Recipe := ⟨w.signed, t, w.target.2, rows, terms⟩
  Input.clause ((← get).clause prem (prove recipe))
  let opts := prem.filter (← get).sat.unassigned
  if opts.size ≥ 2 then
    modify fun p => { p with sat := p.sat.decide opts[0]!.flip }

end OAI.NumberTheory.RankCircuits.Tropic.Linear
