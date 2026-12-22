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
    let ls : Array (TSyntax [``Lean.Parser.Tactic.simpStar, ``Lean.Parser.Tactic.simpErase,
        ``Lean.Parser.Tactic.simpLemma]) ← xs.mapM fun x => do
      let l ← `(Lean.Parser.Tactic.simpLemma| $x:term)
      return ⟨l.raw⟩
    let cands : Array (String × TSyntax `tactic) := #[
      ("cash", ← `(tactic| cash only [$xs,*] unfold [$ns,*])),
      ("lcash", ← `(tactic| lcash only [$xs,*] unfold [$ns,*])),
      ("cashS", ← `(tactic| ($split:tactic; all_goals cash [$xs,*] unfold [$ns,*]))),
      ("lcashS", ← `(tactic| ($split:tactic; all_goals lcash [$xs,*] unfold [$ns,*]))),
      ("xtrop", ← `(tactic| xtrop over Real only [$xs,*] unfold [$ns,*])),
      ("xtropC", ← `(tactic| xtrop +cash over Real only [$xs,*] unfold [$ns,*])),
      ("pos", ← `(tactic| positivity)),
      ("lin", ← `(tactic| linarith only [$xs,*])),
      ("nlin", ← `(tactic| nlinarith only [$xs,*])),
      ("simp", ← `(tactic| simp [$ls,*])),
      ("norm", ← `(tactic| norm_num [$ls,*]))]
    for (name, tac) in cands do
      if let some ms ← probeOne 40000 (evalTactic tac) then
        out := out ++ s!" {name}={ms}"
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
