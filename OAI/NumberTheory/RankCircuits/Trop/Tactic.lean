/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.Basic
public meta import OAI.NumberTheory.RankCircuits.Trop.Attr
public meta import OAI.NumberTheory.RankCircuits.Trop.Parse
public meta import OAI.NumberTheory.RankCircuits.Trop.Search
public import OAI.NumberTheory.RankCircuits.Trop.Expand
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.ConfigEval

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean Meta Elab Tactic

public section

syntax (name := tropTac)
  "trop" Lean.Parser.Tactic.optConfig (ppSpace &"over" ppSpace term:max)? (ppSpace &"only")?
  (" [" term,* "]")?
  : tactic

end

meta section

public structure Config extends Parse.Config where
  ring : Bool := false
  powLimit : Nat := 6
  ringSteps : Nat := 500
  -- Optional extra sanity check on proof generation (not needed for
  -- soundness: like other tactic proofs these go through the kernel).
  check : Bool := false

private declare_config_elab elabConfig Config

public def ensure (tag : String) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "{tag}: got metavariables in {e}"
  return e

public def collectArgs
    (tag : String) (hook : Parse.Hook) (auto : Bool) (goal : Expr) (args : Array Expr)
    : MetaM (Array (Expr × Expr) × Array Expr × Array Expr) := do
  unless ← isProp goal do
    throwError "{tag}: expected proposition"
  let mut facts := #[]
  let mut hints := #[]
  let mut hintTypes := #[]
  for a in args do
    let a ← ensure tag (← hook.arg (← ensure tag a))
    let k ← ensure tag (← inferType a)
    if ← isProp k then
      facts := facts.push (k, a)
    else
      hints := hints.push a
      hintTypes := hintTypes.push k
  if auto then
    for d in ← getLCtx do
      if !d.isImplementationDetail then
        let t ← instantiateMVars d.type
        if !t.hasExprMVar && (← isProp t) then
          facts := facts.push (t, d.toExpr)
  return (facts, hints, hintTypes)

public def finishMeta (tag : String) (check : Bool) (goal : Expr) (runSolve : Expr → MetaM Expr)
    : MetaM Expr := do
  let goal ← ensure tag goal
  let proof ← withNewMCtxDepth (runSolve goal)
  let mctx ← getMCtx
  if (proof.findLevelMVar? fun u => (mctx.findLevelDecl? u).isNone).isSome then
    throwError "{tag}: unresolved level metavariables"
  if check then
    Meta.check proof
    unless ← isDefEq (← inferType proof) goal do
      throwError "{tag}: invalid proof type"
  return proof

private def solve
    (hook : Parse.Hook) (cfg : Config) (auto : Bool) (goal : Expr) (type? : Option Expr)
    (args : Array Expr)
    : MetaM Expr := do
  let (facts, hints, hintTypes) ← collectArgs "trop" hook auto goal args
  let f? ←
    if let some k := type? <|> hintTypes[0]? then
      Parse.field? (← ensure "trop" k)
    else
      Parse.inferField? cfg.toConfig (goal :: facts.toList.map Prod.fst)
  let some f := f?
    | throwError "trop: could not infer a linearly ordered field; try `over K`"
  let neg := mkFVar (← mkFreshFVarId)
  let cutoff := if cfg.ring then min cfg.powLimit 64 else 0
  let s ← Parse.run ⟨f, cfg.toConfig, hook⟩ cutoff goal neg facts hints
  let p := if cfg.ring then Expand.expand s cfg.ringSteps else s.p
  let some pr ← refute p
    | throwError "trop: failed to find contradiction"
  let proof := lam #[mkNot goal] (pr.abstract #[neg])
  ensure "trop" (mkApp2 (mkConst ``Classical.byContradiction) goal proof)

public def proveMeta
    (hook : Parse.Hook) (config : Config) (auto : Bool) (goal : Expr) (k : Option Expr)
    (args : Array Expr)
    : MetaM Expr :=
  finishMeta "trop" config.check goal (solve hook config auto · k args)

public def evalTropWith (hook : Parse.Hook) : Tactic := fun stx =>
  withMainContext do
    let `(tactic| trop $cfg:optConfig $[over $k]? $[only%$onlyTk]? $[[$args,*]]?) := stx
      | throwUnsupportedSyntax
    let config ← elabConfig cfg
    let g ← getMainGoal
    let k ← k.mapM (fun t => Term.withSynthesize (Term.elabType t))
    let args ← (args.map (·.getElems) |>.getD #[]).mapM (fun t => elabTerm t none)
    g.checkNotAssigned `trop
    let proof ← proveMeta hook config onlyTk.isNone (← g.getType) k args
    g.assign proof
    replaceMainGoal []

@[tactic tropTac]
public def evalTrop : Tactic := evalTropWith {}

end

end OAI.NumberTheory.RankCircuits.Tropic
