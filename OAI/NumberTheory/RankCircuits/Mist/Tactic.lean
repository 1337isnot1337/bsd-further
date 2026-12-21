/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public meta import OAI.NumberTheory.RankCircuits.Mist.Parser
public meta import OAI.NumberTheory.RankCircuits.Mist.Search
public meta import OAI.NumberTheory.RankCircuits.Trop.Tactic
public meta import Lean.Elab.ConfigEval
public meta import Lean.Elab.Tactic.ElabTerm

public section
namespace OAI.NumberTheory.RankCircuits.Mist

open Lean Meta Elab Tactic

/--
Exact multiplication and inequality reasoning on real numbers.
`mist`, `mist [facts]`, `mist only [facts]`.
-/
syntax (name := mistTac)
  &"mist" Lean.Parser.Tactic.optConfig (ppSpace &"only")? (" [" term,* "]")?
  (ppSpace &"unfold" " [" ident,* "]")?
  : tactic

meta section

private structure Config extends parse : Parser.Config where
  check : Bool := false

private declare_config_elab evalConfig Config

private def proveCore (ctx : Parser.Ctx) (auto : Bool) (args : Array Expr) (goal : Expr)
    : MetaM Expr := do
  let (facts, hints, _) ← Tropic.collectArgs "mist" {} auto goal args
  let neg := mkFVar (← mkFreshFVarId)
  let pb ← Parser.run ctx goal neg facts hints
  let some refutation ← Search.run pb
    | throwError "mist: failed"
  let h := mkLambda `h .default (mkNot goal) (refutation.abstract #[neg])
  Tropic.ensure "mist" (mkApp2 (mkConst ``Classical.byContradiction) goal h)

@[tactic mistTac]
def evalMist : Tactic := fun stx =>
  withMainContext do
    let `(tactic| mist $cfg:optConfig $[only%$tok]? $[[$xs,*]]? $[unfold [$ns,*]]?) := stx
      | throwUnsupportedSyntax
    let c ← evalConfig cfg
    let xs ← (xs.map (·.getElems) |>.getD #[]).mapM fun x => elabTerm x none
    let mut unfolds : NameSet := {}
    for n in (ns.map (·.getElems) |>.getD #[]) do
      unfolds := unfolds.insert (← realizeGlobalConstNoOverloadWithInfo n)
    let g ← getMainGoal
    g.checkNotAssigned `mist
    let h ←
      Tropic.finishMeta "mist" c.check (← g.getType) (proveCore ⟨c.parse, unfolds⟩ tok.isNone xs)
    g.assign h
    replaceMainGoal []

end
end OAI.NumberTheory.RankCircuits.Mist
