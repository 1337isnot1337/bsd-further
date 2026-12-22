/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Mist.Tactic
public import OAI.NumberTheory.RankCircuits.Cash.L
public import OAI.NumberTheory.RankCircuits.XTrop.Tactic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public meta import OAI.NumberTheory.RankCircuits.Mist.Tactic
public meta import OAI.NumberTheory.RankCircuits.Mist.Trigger

/-! Temporary probe: which surviving tactics close the calls of `mist`? -/

public section
namespace OAI.NumberTheory.RankCircuits.Mist

open Lean Meta Elab Tactic

meta section

/-- Run a candidate under its own heartbeat limit; milliseconds on success. The state is put back. -/
def probeOne (limit : Nat) (tac : TacticM Unit) : TacticM (Option Nat) := do
  let s ← saveState
  let hb ← IO.getNumHeartbeats
  let t0 ← IO.monoMsNow
  let ok ←
    withTheReader Core.Context
        (fun c => { c with initHeartbeats := hb, maxHeartbeats := limit * 1000 }) do
      tryCatchRuntimeEx
        (do
          Term.withoutErrToSorry (withoutRecover tac)
          Term.synthesizeSyntheticMVarsNoPostponing
          return (← getUnsolvedGoals).isEmpty)
        (fun _ => return false)
  let t1 ← IO.monoMsNow
  s.restore
  IO.setNumHeartbeats hb
  return if ok then some (t1 - t0) else none

/-- Names of the tagged lemmas in the proof of `g`. -/
def probeRules (g : MVarId) : MetaM (Array Name) := do
  let e ← instantiateMVars (.mvar g)
  let mut tagged : NameSet := {}
  for (_, es) in Trigger.ext.getState (← getEnv) do
    for e in es do
      tagged := tagged.insert e.name
  return e.getUsedConstants.filter tagged.contains

def listText (ns : Array Name) : String :=
  ", ".intercalate (ns.map fun n => toString (`_root_ ++ n)).toList

/-- Parse and run a tactic given as text. -/
def runText (s : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic s with
  | .ok t => evalTactic t
  | .error e => throwError e

/-- The bound `U` of a `Span` hypothesis and the largest literal exponent of `U` in the goal. -/
def spanData (g : MVarId) (x : Term) : TacticM (Term × Nat) := do
  let h ← elabTerm x none
  let ty ← whnfD (← instantiateMVars (← inferType h))
  let u := ty.appFn!.appArg!.appArg!
  let goal ← instantiateMVars (← g.getType)
  let ks ← IO.mkRef (#[] : Array Nat)
  goal.forEach fun e => do
    if e.isAppOfArity ``HPow.hPow 6 && e.appFn!.appArg! == u then
      if let some k := e.appArg!.nat? then ks.modify (·.push k)
  let k := (← ks.get).foldl max 0
  return (← Term.exprToSyntax u, if k == 0 then 10000 else k)

@[tactic mistTac]
def evalProbe : Tactic := fun stx =>
  withMainContext do
    let `(tactic| mist $_:optConfig $[only%$tok]? $[[$xs,*]]? $[unfold [$ns,*]]?) := stx
      | throwUnsupportedSyntax
    let xs : Array Term := (xs.map (·.getElems)).getD #[]
    let ns : Array Ident := (ns.map (·.getElems)).getD #[]
    let g ← getMainGoal
    let before ← saveState
    let t0 ← IO.monoMsNow
    evalMist stx
    let t1 ← IO.monoMsNow
    let rules ← probeRules g
    let after ← saveState
    before.restore
    let mut out := s!"mist={t1 - t0}"
    let split ← `(tactic|
      repeat' first | intro _ | apply And.intro | apply Iff.intro)
    let mut solved := false
    for (name, tac) in #[
        ("cash", ← `(tactic| cash only [$xs,*] unfold [$ns,*])),
        ("lcash", ← `(tactic| lcash only [$xs,*] unfold [$ns,*])),
        ("lcashS", ← `(tactic| ($split:tactic; all_goals lcash [$xs,*] unfold [$ns,*])))] do
      if let some ms ← probeOne 100000 (evalTactic tac) then
        out := out ++ s!" {name}={ms}"
        solved := true
    unless solved do
      let mut more : Array (String × TacticM Unit) := #[]
      for (name, tac) in #[
          ("xc", ← `(tactic| xtrop +cash +canonProp over Real only [$xs,*] unfold [$ns,*])),
          ("xcFree", ← `(tactic| xtrop +cash +canonProp only [$xs,*] unfold [$ns,*])),
          ("xcS", ← `(tactic| ($split:tactic; all_goals
            xtrop +cash +canonProp over Real [$xs,*] unfold [$ns,*]))),
          ("all", ← `(tactic| lcash +allPairs only [$xs,*] unfold [$ns,*]))] do
        more := more.push (name, evalTactic tac)
      let unfolds ← ns.mapM fun n => realizeGlobalConstNoOverload n
      let facts : TacticM Unit := do
        for x in xs do evalTactic (← `(tactic| have := $x))
        unless ns.isEmpty do runText s!"try simp only [{listText unfolds}] at *"
      more := more.push ("grind", do facts; runText s!"grind [{listText rules}]")
      more := more.push ("simpall", do facts; evalTactic (← `(tactic| simp_all)))
      if ns.any (fun n => n.getId.eraseMacroScopes == `Span) then
        let (u, k) ← spanData g xs[0]!
        let ku := Syntax.mkNumLit (toString (k - 1))
        let kk := Syntax.mkNumLit (toString k)
        let x := xs[0]!
        let step ← `(((Nat.mul_le_mul_right ($u ^ $ku) (($x).1)).trans_eq
          (pow_succ' $u $ku).symm : 100 * $u ^ $ku ≤ $u ^ $kk))
        out := out ++ s!" [k {k}]"
        for (name, tac) in #[
            ("st", ← `(tactic| lcash only [$xs,*, $step] unfold [$ns,*])),
            ("stAll", ← `(tactic| lcash +allPairs only [$xs,*, $step] unfold [$ns,*])),
            ("stCash", ← `(tactic| cash only [$xs,*, $step] unfold [$ns,*])),
            ("stX", ← `(tactic| xtrop +cash over Real only [$xs,*, $step] unfold [$ns,*]))] do
          more := more.push (name, evalTactic tac)
      for (name, tac) in more do
        if let some ms ← probeOne 100000 tac then out := out ++ s!" {name}={ms}"
    let goal ← withOptions (fun o => o.set `format.width (100000 : Nat)) do ppExpr (← g.getType)
    let mut types := #[]
    for x in xs do
      let s ← saveState
      let t ←
        try
          let e ← withoutRecover (elabTerm x none)
          let t ← withOptions (fun o => o.set `format.width (100000 : Nat)) do
            ppExpr (← instantiateMVars (← inferType e))
          pure (toString t)
        catch _ => pure "?"
      s.restore
      types := types.push t
    after.restore
    let pos := (← getFileMap).toPosition (stx.getPos?.getD 0)
    logInfo m!"MISTPROBE line={pos.line}:{pos.column} {out}\nRULES {rules}\nGOAL {goal}\n\
      FACTS {"\n  ".intercalate types.toList}"

end
end OAI.NumberTheory.RankCircuits.Mist
