/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XTrop.Tactic
public meta import OAI.NumberTheory.RankCircuits.XTrop.Tactic

/-!
# `trop`

The form of `xtrop` used for most size comparisons: the same decision procedure without
products of terms (tier 0) and with a higher effort limit.
-/

namespace OAI.NumberTheory.RankCircuits.Tropic

open Lean Elab Tactic

public section

/--
Prove an ordered field or asymptotic claim from the hypotheses and the given facts and
term hints; with `only`, from the given facts alone. Takes the options of `xtrop`.
-/
syntax (name := tropTac)
  "trop" Lean.Parser.Tactic.optConfig (ppSpace &"over" ppSpace term:max)? (ppSpace &"only")?
  (" [" term,* "]")?
  : tactic

end

public meta section

/-- The options of `trop`, for tactics that call the solver directly. -/
structure Config extends X.Config where
  tier := some 0
  effort := 1000000

/-- Run `trop` with the parser hooks of a derived tactic. Options in the syntax win over `Config`. -/
def evalTropWith (hook : Parse.Hook) : Tactic := fun stx => do
  let `(tactic| trop $cfg:optConfig $[over $k]? $[only%$onlyTk]? $[[$args,*]]?) := stx
    | throwUnsupportedSyntax
  let defaults ← `(Lean.Parser.Tactic.optConfig| (tier := 0) (effort := 1000000))
  let cfg := Lean.Parser.Tactic.appendConfig defaults cfg
  X.evalXTropWith { toHook := hook }
    (← `(tactic| xtrop $cfg:optConfig $[over $k]? $[only%$onlyTk]? $[[$args,*]]?))

@[tactic tropTac]
def evalTrop : Tactic := evalTropWith {}

end

end OAI.NumberTheory.RankCircuits.Tropic
