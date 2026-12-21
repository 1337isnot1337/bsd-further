/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Mist.Lift
public meta import OAI.NumberTheory.RankCircuits.Mist.Lower
public meta import OAI.NumberTheory.RankCircuits.Mist.Trigger
public meta import OAI.NumberTheory.RankCircuits.Trop.Parse

/-! Parser for mist, reusing shared head-step, literal, and Boolean helpers from `Trop.Parse`. -/

@[expose]
public noncomputable def OAI.NumberTheory.RankCircuits.Mist.kit
    : OAI.NumberTheory.RankCircuits.Tropic.Kit := {
  K := ℝ
}

public meta section

namespace OAI.NumberTheory.RankCircuits.Mist.Parser

open Lean Meta
open OAI.NumberTheory.RankCircuits.Tropic

structure Config extends Lower.Config where
  zeta : Bool := true
  canon : Bool := true
  canonProp : Bool := false
  depth : Nat := 4
  rounds : Nat := 16
  discrete : Bool := true

structure Ctx where
  cfg : Config
  unfolds : NameSet := {}

structure State where
  data : Lower.State
  parseScalar : Std.HashMap Expr Var := {}
  parseProp : Std.HashMap Expr Lit := {}
  atomic : Std.HashMap Expr Var := {}
  atomicProp : Std.HashMap Expr Lit := {}
  queue : Array Expr := #[]

abbrev M := ReaderT Ctx (StateRefT State Canon.M)

private def putLower {α : Type} (p : Lower.M α) : M α :=
  modifyGet fun s =>
    let (a, data) := p s.data
    (a, { s with data })

private def canon (e : Expr) (prop := false) : M Expr := do
  let c := (← read).cfg
  if if prop then !c.canonProp else !c.canon then return e
  liftM <| Canon.canon c.zeta prop c.depth e

private def atom (e : Expr) : M Var := do
  let k ← canon e
  if let some x := (← get).atomic[k]? then return x
  let x ← putLower (Lower.fresh e)
  modify fun s => { s with atomic := s.atomic.insert k x, queue := s.queue.push e }
  return x

private def step? (e : Expr) (surface := true) : M (Option Expr) := do
  if let some r ← Parse.stepHead? (← read).cfg.zeta e then return some r
  if surface then
    if let .const n _ := e.getAppFn then
      if n == ``Ne || (← read).unfolds.contains n then
        return ← withTransparency .all <| unfoldDefinition? e
  return none

private partial def head (e : Expr) (surface := true) : M Expr := do
  Core.checkSystem "mist"
  if let some u ← step? e surface then head u surface else pure e

private def real : Expr := mkConst ``Real

private def defeq (x y : Expr) : M Bool :=
  if x == y then pure true else withTransparency .instances (isDefEq x y)

private def readNat (e : Expr) : M (Option Nat) := do Parse.readNatLit? (← head e false)

private def readInt (e : Expr) : M (Option Int) := do Parse.readIntLit? (← head e false)

private def onScalar (e : Expr) (k : Expr → M Var) : M Var := do
  let bin a b x y op := do
    unless (← defeq a real) && (← defeq b real) do
      return ← atom e
    putLower (op (← k x) (← k y))
  match_expr e with
  | OfNat.ofNat _ n _ =>
    match ← readNat n with
    | some 0 => putLower Lower.zero
    | some 1 => putLower Lower.one
    | some n => putLower (Lower.nat n)
    | _ => atom e
  | Nat.cast _ _ n =>
    if let some n ← readNat n then putLower (Lower.nat n) else atom e
  | HAdd.hAdd a b _ _ x y =>
    bin a b x y Lower.add
  | HSub.hSub a b _ _ x y =>
    bin a b x y Lower.sub
  | HMul.hMul a b _ _ x y =>
    bin a b x y Lower.mul
  | HDiv.hDiv a b _ _ x y =>
    bin a b x y Lower.div
  | Min.min _ _ x y =>
    putLower (Lower.inf (← k x) (← k y))
  | Max.max _ _ x y =>
    putLower (Lower.sup (← k x) (← k y))
  | Neg.neg _ _ x =>
    putLower (Lower.neg (← k x))
  | Inv.inv _ _ x =>
    putLower (Lower.inv (← k x))
  | abs _ _ _ x =>
    let v ← k x
    putLower do Lower.sup v (← Lower.neg v)
  | HPow.hPow a b _ _ x n =>
    if ← defeq a real then
      if ← defeq b (mkConst ``Nat) then
        if let some m ← readNat n then return ← putLower (Lower.pow (← k x) m)
      else if ← defeq b (mkConst ``Int) then
        if let some m ← readInt n then return ← putLower (Lower.zpow e (← k x) m)
    atom e
  | Real.exp x => putLower (Lower.exp (← k x))
  | Real.log x => putLower (Lower.logTerm (← k x))
  | Real.sqrt x => putLower (Lower.sqrt (← k x))
  | _ => atom e

private partial def scalar (e : Expr) : M Var := do
  let e ← head e
  if let some v := (← get).parseScalar[e]? then return v
  let v ← withIncRecDepth <| onScalar e scalar
  putLower (Lower.variableCore v)
  modify fun s => { s with parseScalar := s.parseScalar.insert e v }
  return v

private def opaqueProp (p : Expr) : M Lit := do
  let k ← canon p true
  if let some v := (← get).atomicProp[k]? then return v
  let v ← putLower (Lower.atom p)
  modify fun s => { s with atomicProp := s.atomicProp.insert k v }
  return v

private inductive Kind where
  | le
  | lt
  | eq

private def realCmp (p x y : Expr) (op : Kind) : M Lit := do
  let u ← scalar x
  let v ← scalar y
  putLower <| match op with
    | .eq => Lower.eqLit p u v
    | .le => Lower.leLit p u v
    | .lt => Lower.ltLit p u v

private def discreteCmp (p x y : Expr) (nat : Bool) (op : Kind) : M Lit := do
  let cast z := mkAppOptM (if nat then ``Nat.cast else ``Int.cast) #[real, none, z]
  let liftFn := mkConst (if nat then ``liftN else ``liftZ)
  let rule :=
    match op with
    | .eq => ``DiscreteLift.eq
    | .le => ``DiscreteLift.le
    | .lt => ``DiscreteLift.lt
  let h ← mkAppM rule #[liftFn, x, y]
  let q := (← inferType h).appArg!
  let l ← realCmp q (← cast x) (← cast y) op
  putLower (Lower.connected p l h)

private def cmp (p type x y : Expr) (op : Kind) : M Lit := do
  if ← defeq type real then return ← realCmp p x y op
  if (← read).cfg.discrete then
    if ← defeq type (mkConst ``Nat) then return ← discreteCmp p x y true op
    if ← defeq type (mkConst ``Int) then return ← discreteCmp p x y false op
  opaqueProp p

private def onProp (p : Expr) (k : Expr → M Lit) : M Lit := do
  let kind ← Parse.form p
  match kind with
  | .tt =>
    let a ← opaqueProp p
    putLower (Lower.unit a (mkConst ``True.intro))
    return a
  | .ff =>
    let a ← opaqueProp p
    putLower (Lower.unit a.flip (lam #[p] (mkBVar 0)))
    return a
  | .un x =>
    putLower (Lower.connected p (← k x).flip (mkApp (mkConst ``Iff.refl) p))
  | .and x y | .or x y | .imp x y | .iff x y =>
    putLower (Lower.input (Parse.propBin p x y (← k x) (← k y) kind false))
  | .eq t x y =>
    cmp p t x y .eq
  | .order t strict flip _ x y =>
    let op := if strict then .lt else .le
    if flip then cmp p t y x op else cmp p t x y op
  | .cmp .. | .atom => opaqueProp p

private partial def proposition (p : Expr) : M Lit := do
  let p ← head p
  if let some l := (← get).parseProp[p]? then return l
  let l ← withIncRecDepth <| onProp p proposition
  modify fun s => { s with parseProp := s.parseProp.insert p l }
  return l

private def fact (p h : Expr) : M Unit := do
  let p ← head p
  if p.isAppOfArity ``Eq 3 then
    if ← defeq (p.getArg! 0) real then
      putLower (Lower.realEq (← scalar (p.getArg! 1)) (← scalar p.appArg!) h)
      return
  putLower (Lower.unit (← proposition p) h)

private def triggers : M Unit := do
  for _ in [:(← read).cfg.rounds] do
    let todo ← modifyGet fun s => (s.queue, { s with queue := #[] })
    if todo.isEmpty then break
    for x in todo do
      let rules := Trigger.entries x (← getEnv)
      if !rules.isEmpty then
        let x ←
          if x.isApp then
            pure <| mkApp x.appFn! (← head x.appArg! false)
          else
            pure x
        for e in rules do
          if let some (p, h) ← Trigger.instantiate? x e then
            fact p h

private def process (goal neg : Expr) (facts : Array (Expr × Expr)) (hints : Array Expr)
    : M Lower.State := do
  putLower (Lower.unit (← proposition goal).flip neg)

  for (p, h) in facts do
    fact p h
  for x in hints do
    unless ← defeq (← inferType x) real do
      throwError "mist: expected real term or proof"
    discard <| scalar x
  triggers
  return (← get).data

def run (ctx : Ctx) (goal neg : Expr) (facts : Array (Expr × Expr)) (hints : Array Expr)
    : MetaM Lower.State :=
  let f : FieldCtx := ⟨.zero, real, mkConst ``kit⟩
  let s : State := { data := Lower.init ctx.cfg.toConfig f }
  ((process goal neg facts hints ctx).run' s).run' {}

end OAI.NumberTheory.RankCircuits.Mist.Parser
