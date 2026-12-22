module

public import OAI.NumberTheory.RankCircuits.Tally.ValBounds

public meta section

namespace OAI.NumberTheory.RankCircuits.Tally

open Lean Meta Elab Tactic
open Parser.Tactic (optConfig)
open NSA Growth Engine

namespace Val

structure Build where
  /-- First residue scale seen, if any. -/
  scale? : Option Expr
  run : Expr → MetaM Expr
  deriving Inhabited

def field (g : Expr) : Expr := mkApp (mkConst ``NSA.Scale.R) g

def number (k : Nat) : Build := ⟨none,fun g => mkNumeral (field g) k⟩

def Build.unary (n : Name) (x : Build) : Build :=
  ⟨x.scale?,fun g => do mkAppM n #[← x.run g]⟩

def Build.binary (n : Name) (x y : Build) : Build :=
  ⟨x.scale? <|> y.scale?,fun g => do mkAppM n #[← x.run g, ← y.run g]⟩

/-- Recover a residue expression realizing the given value. -/
partial def recover (e : Expr) : MetaM Build := withIncRecDepth do
  let e ← Engine.head e
  let n := e.getAppFn.constName?.getD .anonymous
  if e.isAppOfArity ``NSA.Scale.R.val 2 then
    return ⟨some (e.getArg! 0),fun g => do
      unless ← Engine.hasType e.appArg! (field g) do
        throwError "value at different residue scale:{indentExpr e}"
      return e.appArg!⟩
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some k := (e.getArg! 1).rawNatLit? then return number k
  if n == ``NSA.std && e.isApp then
    return ⟨none, fun g => mkAppM ``NSA.Scale.ofReal #[g,e.appArg!]⟩
  if [``Nat.cast,``Int.cast,``Rat.cast].contains n && e.isApp then
    return ⟨none, fun g => mkAppOptM n #[some (field g),none,some e.appArg!]⟩
  if [``Neg.neg,``Inv.inv,``abs].contains n && e.isApp then
    return .unary n (← recover e.appArg!)
  if let .app (.app _ x) y := e then
    if [``HAdd.hAdd,``HSub.hSub,``HMul.hMul,``HDiv.hDiv,
        ``Min.min,``Max.max].contains n then
      return .binary n (← recover x) (← recover y)
    if n == ``HPow.hPow then
      let b ← recover x
      return ⟨b.scale?,fun g => do mkAppM n #[← b.run g,y]⟩
  throwError "cannot recover a residue for:{indentExpr e}"

def rebuild (r : Name) (extra : Array Expr) (x y : Build) : MetaM Rel := do
  let some g := x.scale? <|> y.scale?
    | throwError "need a residue coercion to infer residue field"
  let lhs ← x.run g
  let rhs ← y.run g
  let args := #[g] ++ extra ++ #[lhs,rhs]
  let e ← settled (← mkAppOptM r (args.map some))
  return ⟨e.appFn!.appFn!,e.appFn!.appArg!,e.appArg!⟩

partial def valueRel (p : Expr) : MetaM Rel := withIncRecDepth do
  let p ← Engine.head p
  if p.isAppOf ``NSA.Scale.Mod || p.isAppOf ``NSA.Scale.Tiny then
    if let some p' ← withTransparency .default <| delta? p then return ← valueRel p'
  let .app (.app (.app _ s) x) y := p
    | throwError "expected asymptotic relation"
  if p.isAppOf ``AlmostLE then
    return ← rebuild ``vale #[s] (← recover x) (← recover y)
  if p.isAppOf ``AlmostEq then
    return ← rebuild ``vaeq #[s] (← recover x) (← recover y)
  if p.isAppOf ``Grow then
    return ← rebuild ``vgrow #[s,y] (← recover x) (number 0)
  if p.isAppOf ``Much && numeral y 1 then
    return ← rebuild ``vtiny #[s] (← recover x) (number 0)
  throwError "expected supported asymptotic relation"

/-- Check agreement with the original relation via definitional equality. -/
def parse (p : Expr) : MetaM Rel := do
  let p ← settled p
  let r ← valueRel p
  unless ← withTransparency .default <| isDefEq p (mkApp2 r.R r.lhs r.rhs) do
    throwError "residue values don't match:{indentExpr p}"
  return r

def present (p : Expr) : MetaM Expr :=
  deltaExpand p fun n => [``vale,``vaeq,``vgrow,``vtiny].contains n

def runOld (config : TSyntax ``optConfig) (op : Option Term) : TacticM Unit :=
    withMainContext do
      let c ← elabConfig config
      let g ← getMainGoal
      let r ← parse (← g.getType)
      let s ← r.getScalars
      let o ← op.mapM fun stx => elabOp stx s
      let (imp,sides) ← Engine.run s c (Engine.focus r.R r.lhs r.rhs o)
      let p ← mkFreshExprSyntheticOpaqueMVar (← present imp.premise) (← g.getTag)
      g.checkNotAssigned `vfocus_sum
      g.assign (mkApp imp.rule p)
      commitGoals c p.mvarId! sides

def goalTypes : TacticM (Array Expr) := do
  (← getUnsolvedGoals).toArray.mapM fun g => do instantiateMVars (← g.getType)

/-- PROBE: try the macro, report, and continue with the old tactic. -/
@[tactic vfocusTac]
def probe : Tactic := fun stx => do
  let `(tactic| vfocus_sum $config:optConfig $[[$op:term]]?) := stx | throwUnsupportedSyntax
  let start ← saveState
  let goal ← ppGoal (← getMainGoal)
  let mut found := none
  let mut msg := ""
  try
    let some new ← liftMacroM <| Macro.expandMacro? stx | throwError "no macro"
    Term.withoutErrToSorry <| withoutRecover <| evalTactic new
    found := some (← goalTypes)
  catch e => msg ← e.toMessageData.toString
  let shown ← match found with
    | some ts => do pure (toString (← ts.mapM fun t => do return toString (← ppExpr t)))
    | none => pure ""
  start.restore
  runOld config op
  let old ← goalTypes
  let shownOld := toString (← old.mapM fun t => do return toString (← ppExpr t))
  match found with
  | none => logInfoAt stx m!"VFPROBE fail\n{msg}\nGOAL {goal}\nOLD {shownOld}"
  | some ts =>
    if ts == old then logInfoAt stx "VFPROBE same"
    else logInfoAt stx m!"VFPROBE diff\nNEW {shown}\nOLD {shownOld}"

end Val
end OAI.NumberTheory.RankCircuits.Tally
