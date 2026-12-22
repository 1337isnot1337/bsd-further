/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Trop.Basic
public meta import OAI.NumberTheory.RankCircuits.Trop.Attr
public meta import OAI.NumberTheory.RankCircuits.Trop.Parse
public meta import OAI.NumberTheory.RankCircuits.Trop.Search
public import OAI.NumberTheory.RankCircuits.Trop.Expand
public import OAI.NumberTheory.RankCircuits.XTrop.Tactic
public meta import OAI.NumberTheory.RankCircuits.XTrop.Tactic
public meta import Lean.Util.NumObjs
public meta import Lean.Meta.CollectFVars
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

private def proveOld
    (hook : Parse.Hook) (config : Config) (auto : Bool) (goal : Expr) (k : Option Expr)
    (args : Array Expr)
    : MetaM Expr :=
  finishMeta "trop" config.check goal (solve hook config auto · k args)

/-! PROBE: run the xtrop engine on the same problem and report, then use the old proof. -/

private def timed (limit : Bool) (run : MetaM Expr)
    : MetaM (Except Exception Expr × Nat × Nat) := do
  modify fun s => { s with cache := {} }
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let limited : MetaM Expr :=
    if limit then
      withTheReader Core.Context
        (fun c => { c with initHeartbeats := h0, maxHeartbeats := 400000000 }) run
    else
      run
  let r : Except Exception Expr ←
    tryCatchRuntimeEx (do let p ← limited; return Except.ok p) (fun e => return Except.error e)
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  return (r, (t1 - t0) / 1000, (h1 - h0) / 1000)

private def kernelTime (proof : Expr) : MetaM (Option Nat) := do
  let env ← getEnv
  let lctx ← getLCtx
  let t0 ← IO.monoNanosNow
  match Kernel.check env lctx proof with
  | .ok _ =>
    let t1 ← IO.monoNanosNow
    return some ((t1 - t0) / 1000)
  | .error _ => return none

private def usedFVars (e : Expr) : MetaM FVarIdSet := do
  let s ← (collectFVars {} e).addDependencies
  return s.fvarSet

private def describe (name : String) (r : Except Exception Expr × Nat × Nat) : MetaM String := do
  match r with
  | (.ok p, us, hb) =>
    let k ← kernelTime p
    let n ← p.numObjs
    return s!"{name} ok {us} {hb} {k.getD 0} {n}"
  | (.error e, us, hb) =>
    let m ← e.toMessageData.toString
    let m := ((m.replace "\n" " ").take 60).toString
    return s!"{name} fail {us} {hb} 0 0 <{m}>"

public def proveMeta
    (hook : Parse.Hook) (config : Config) (auto : Bool) (goal : Expr) (k : Option Expr)
    (args : Array Expr) (sect : Array (Name × FVarId) := #[])
    : MetaM Expr := do
  let start ← IO.getNumHeartbeats
  let saved ← Meta.saveState
  let xhook : X.Hook := { toHook := hook }
  let base : X.Config := {
    parsing := config.toConfig
    grids := false
    tier := some 0
    effort := 1000000000
    powLimit := 0
  }
  let xs : Array (String × X.Config) := #[
    ("p0", base),
    ("p6", { base with powLimit := 6 }),
    ("gr", { base with powLimit := 6, grids := true, effort := 300000 })
  ]
  let mut shots := #[]
  for (n, c) in xs do
    let r ← timed true (X.proveMeta xhook c auto goal k args)
    saved.restore
    shots := shots.push (n, r)
  IO.setNumHeartbeats start
  let old ← timed false (proveOld hook config auto goal k args)
  let mid ← IO.getNumHeartbeats
  let warm ← kernelTime (mkConst ``True)
  let mut line := s!"TROPPROBE ring={config.ring} {warm.isSome}"
  for (n, r) in #[("old", old)] ++ shots do
    line := s!"{line} | {← describe n r}"
  if let .ok p := old.1 then
    let us ← usedFVars p
    for (n, r) in shots do
      if let .ok q := r.1 then
        let vs ← usedFVars q
        for (v, x) in sect do
          if vs.contains x && !us.contains x then line := s!"{line} | {n}+{v.eraseMacroScopes}"
          if us.contains x && !vs.contains x then line := s!"{line} | {n}-{v.eraseMacroScopes}"
  IO.setNumHeartbeats mid
  logInfo line
  match old.1 with
  | .ok p => return p
  | .error e => throw e

public def evalTropWith (hook : Parse.Hook) : Tactic := fun stx =>
  withMainContext do
    let `(tactic| trop $cfg:optConfig $[over $k]? $[only%$onlyTk]? $[[$args,*]]?) := stx
      | throwUnsupportedSyntax
    let config ← elabConfig cfg
    let g ← getMainGoal
    let k ← k.mapM (fun t => Term.withSynthesize (Term.elabType t))
    let args ← (args.map (·.getElems) |>.getD #[]).mapM (fun t => elabTerm t none)
    g.checkNotAssigned `trop
    let mut sect : Array (Name × FVarId) := #[]
    for (n, x) in (← readThe Term.Context).sectionFVars do
      if x.isFVar then sect := sect.push (n, x.fvarId!)
    let proof ← proveMeta hook config onlyTk.isNone (← g.getType) k args sect
    g.assign proof
    replaceMainGoal []

@[tactic tropTac]
public def evalTrop : Tactic := evalTropWith {}

end

end OAI.NumberTheory.RankCircuits.Tropic
