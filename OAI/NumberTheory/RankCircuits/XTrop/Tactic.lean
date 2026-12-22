/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XTrop.Dependency
public import OAI.NumberTheory.RankCircuits.XTrop.Augment
public import OAI.NumberTheory.RankCircuits.XTrop.Adapter
public import OAI.NumberTheory.RankCircuits.Cash.Field
public meta import OAI.NumberTheory.RankCircuits.Trop.Parse
public meta import OAI.NumberTheory.RankCircuits.Cash.Frontend
public meta import OAI.NumberTheory.RankCircuits.XTrop.Label
public meta import OAI.NumberTheory.RankCircuits.XTrop.Solve
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.ConfigEval

/-!
Variant of the trop frontend (based closely on Trop/Tactic), reusing
`Tropic.Parse` with Cash, adapter-lifting, and grid-label callbacks.
-/
namespace OAI.NumberTheory.RankCircuits.Tropic.X

open Lean Meta Elab Tactic

public section

syntax (name := xtropTac)
  &"xtrop" Lean.Parser.Tactic.optConfig (ppSpace &"over" ppSpace term:max)? (ppSpace &"only")?
  (" [" term,* "]")? (colGt " unfold" " [" ident,* "]")?
  : tactic

end

meta section

public structure Config extends parsing : Parse.Config where
  cash : Bool := false
  grids : Bool := true
  integers : Bool := false
  tier : Option Nat := none
  effort : Nat := 300000
  pairs : Nat := 600
  powLimit : Nat := 6
  check : Bool := false

public structure Hook extends Parse.Hook where
  setup : FieldCtx → Label.Setup := Label.Setup.std
  seed : Expr → MetaM (Label.Seed Expr) := fun _ => pure {}

private structure Flags extends Config where
  toUnfold : NameSet := {}

private structure ExtState where
  labels : Label.Data := {}
  lifts : Std.HashMap Expr (Option Adapter) := {}
  extra : Std.HashMap Nat Dag.Recipe := {}
  rules : Array (Expr × List Cash.Rule) := #[]
  hints : Ks := {}

private inductive Via
  | eq
  | weak
  | strict

private def explicit? (flags : Flags) (e : Expr) : MetaM (Option Expr) := do
  if flags.toUnfold.isEmpty then return none
  match e.getAppFn with
  | .const n _ =>
    if flags.toUnfold.contains n then
      withTransparency .all (delta? e)
    else
      return none
  | .fvar id =>
    if flags.toUnfold.contains id.name then
      if let some v := (← id.getDecl).value? then
        let v ← instantiateMVars v
        if !v.hasExprMVar then return some (mkAppN v e.getAppArgs)
    return none
  | _ => return none

private def step? (flags : Flags) (e : Expr) : MetaM (Option Expr) := do
  let t := e.cleanupAnnotations
  if t != e then return some t
  if let some t ← Parse.step? flags.parsing e then return some t
  explicit? flags e

private def field? (cfg : Flags) (k : Expr) : MetaM (Option FieldCtx) := do
  if cfg.cash then
    if let some l ← Cash.preferred? k then
      if let some f ← Parse.field? l then return some f
  Parse.field? k

/-- Guess the carrier from hint types, then goals/hypotheses in order. -/
private def inferField? (cfg : Flags) (hintTypes : Array Expr) (props : List Expr)
    : MetaM (Option FieldCtx) := do
  for k in hintTypes do
    if let some f ← field? cfg k then return some f
  if let some f ← Parse.inferField? cfg.parsing props (step? cfg) (field? cfg) then return some f
  if cfg.cash then Parse.field? (mkConst ``Rat) else return none

private def scan
    (f : FieldCtx) (flags : Flags) (hook : Hook) (goal goalNeg : Expr) (facts : Array (Expr × Expr))
    (hints : Array Expr)
    : MetaM (Sheet × Ks) := do
  let st ← IO.mkRef ({} : ExtState)
  let base : Cash.Base := ⟨f.u, f.type, f.fn ``NF.setup⟩
  let setup := hook.setup f
  let modLabels (fn : Label.Data → Label.Data) : Parse.M Unit :=
    st.modify fun s => { s with labels := fn s.labels }
  let adapter (X : Expr) : Parse.M (Option Adapter) := do
    if !flags.cash then return none
    if let some r := (← st.get).lifts[X]? then return r
    let r ← adapter? f X
    st.modify fun s => { s with lifts := s.lifts.insert X r }
    return r
  let aliasOf (e : Expr) (v : Var) (proof : Expr) : Parse.M Var := do
    let z ← Parse.dag (Dag.fresh e)
    let h := mkApp3 (← Parse.fn ``Op.aliasEq) z.e v.e proof
    st.modify fun s => { s with extra := s.extra.insert z.idx (.scale v 1 1 h) }
    return z
  let fallback? (recK : Expr → Parse.M Var) (e : Expr) : Parse.M (Option Var) := do
    -- Expose syntax under the outermost operation (e.g., cast).
    if flags.cash || !flags.toUnfold.isEmpty then
      if let .app fn x := e then
        if let some y ← step? flags x then return some (← recK (mkApp fn y))
    if flags.cash then
      let tr ← Cash.triggers e
      for rule in tr.rw do
        if let some a ← rule.apply? base e then
          let some (_, _, rhs) := a.type.eq?
            | throwError "xtrop: bad cash rule"
          return some (← aliasOf e (← recK rhs) a.pf)
      if !tr.facts.isEmpty then
        let idx ←
          st.modifyGet fun s => (s.rules.size, { s with rules := s.rules.push (e, tr.facts) })
        Parse.pushPending (.custom idx)
    return none
  let seed (e : Expr) : Parse.M (Label.Seed Expr) := do
    if e.isAppOfArity ``Nat.cast 3 then
      if ← Parse.unaryOK e ``Op.natCast then return .ofInt setup f ``G.nat e.appArg!
      return {}
    if e.isAppOfArity ``Int.cast 3 then
      if ← Parse.unaryOK e ``G.integerCast then return .ofInt setup f ``G.int e.appArg!
      return {}
    hook.seed e
  let liftComparison (recK : Expr → Parse.M Var) (e : Expr) (a : Adapter) (x y : Expr) (how : Via)
      : Parse.M Lit := do
    let xx ← recK (mkApp a.send x)
    let yy ← recK (mkApp a.send y)
    let d ← Parse.dag (Dag.diff xx yy)
    let mk n := mkApp2 (a.ap f n) x y
    let both := if let .eq := how then true else false
    let gap := if a.discrete then some (mkApp (mk ``Map.gap) Cash.rflTrue) else none
    modLabels (·.ask d ⟨true, both, gap⟩)
    match how with
    | .eq => Parse.iffLink e d.zero (mk ``Map.eq)
    | .weak => Parse.iffLink e d.np (mk ``Map.weak)
    | .strict => Parse.iffLink e d.np.flip (mk ``Map.strict)
  let cb : Parse.Callbacks := {
    tag := "xtrop"
    step? := fun _ e => step? flags e
    homOps := true
    fallback?
    onBinOp := fun name z x y => do
      if name == ``Op.sup then modLabels (·.op z (.max x y))
      if name == ``Op.inf then modLabels (·.op z (.min x y))
    onAbs := fun z x => modLabels (·.op z (.abs x))
    onParsedK := fun recK e v => do
      if flags.grids then
        let a ← seed e
        if !a.empty then
          let a ← a.elevate recK
          modLabels (·.seed v a)
    onAsk := fun x pos neg gap => modLabels (·.ask x ⟨pos, neg, gap⟩)
    liftEq? := fun recK e k x y => do
      if let some a ← adapter k then return some (← liftComparison recK e a x y .eq)
      return none
    liftOrder? := fun recK e k strict flip x y => do
      let some a ← adapter k
        | return none
      let n :=
        if strict then
          (if flip then ``Map.gt else ``Map.lt)
        else if flip then
          ``Map.ge
        else
          ``Map.le
      unless ← Parse.checkEq e.appFn!.appFn! (a.ap f n) do
        return none
      let (x, y) := if flip then (y, x) else (x, y)
      let l ←
        if strict then
          liftComparison recK e a y x .strict
        else
          liftComparison recK e a x y .weak
      return some l
    hint := fun recK x k => do
      let some a ← adapter k
        | throwError "xtrop: unsupported type for hint {x} (field {f.type})"
      recK (mkApp a.send x)
    onHint := fun v => st.modify fun s => { s with hints := s.hints.insert v.idx }
    pollCustom := fun addFact idx => do
      let (e, rules) := (← st.get).rules[idx]!
      for r in rules do
        if let some a ← r.apply? base e then
          addFact a.type a.pf
  -- No bridge: trigger position after substitution may move
  -- in pathological cases; typically canonicalization suffices here.
  }
  let dag ←
    Parse.run ⟨f, flags.parsing, hook.toHook⟩ (min flags.powLimit 1024) goal goalNeg facts hints cb
  let ext ← st.get
  return (← Label.finish dag setup ext.labels flags.integers ext.extra, ext.hints)

private declare_config_elab elabConfig Config

private def solve
    (hook : Hook) (cfg : Flags) (auto : Bool) (goal : Expr) (type? : Option Expr)
    (args : Array Expr)
    : MetaM Expr := do
  let (facts, hints, hintTypes) ← collectArgs "xtrop" hook.toHook auto goal args
  let f? ←
    if let some k := type? then
      Parse.field? (← ensure "xtrop" k)
    else
      inferField? cfg hintTypes (goal :: facts.toList.map Prod.fst)
  let some f := f?
    | throwError "xtrop: could not infer a linearly ordered field; try `over K`"
  let neg := mkFVar (← mkFreshFVarId)
  let (s, hs) ← scan f cfg hook goal neg facts hints
  let some pr ← X.refute s hs cfg.tier cfg.pairs cfg.effort
    | throwError "xtrop: failed to find contradiction"
  let pr := Lean.ShareCommon.shareCommon pr
  let proof := lam #[mkNot goal] (pr.abstract #[neg])
  unless ← processPostponed false do
    throwError "xtrop: unresolved universe constraints"
  ensure "xtrop" (mkApp2 (mkConst ``Classical.byContradiction) goal proof)

/--
Meta entry point for `xtrop`, as `trop`. Arguments should be
fully elaborated (local context also preferably metavariable-free).
Custom hooks must respect parser invariants including the chosen field.
-/
public def proveMeta
    (hook : Hook) (config : Config) (auto : Bool) (goal : Expr) (k : Option Expr)
    (args : Array Expr)
    (toUnfold : NameSet := {})
    : MetaM Expr :=
  finishMeta "xtrop" config.check goal (solve hook ⟨config, toUnfold⟩ auto · k args)

public def evalXTropWith (hook : Hook) : Tactic := fun stx =>
  withMainContext do
    let `(tactic| xtrop $cfg:optConfig $[over $k]? $[only%$onlyTk]?
        $[[$args,*]]? $[unfold [$ds,*]]?) :=
        stx
      | throwUnsupportedSyntax
    let config ← elabConfig cfg
    let g ← getMainGoal
    let k ← k.mapM (fun t => Term.withSynthesize (Term.elabType t))
    let args ← (args.map (·.getElems) |>.getD #[]).mapM (fun t => elabTerm t none)
    g.checkNotAssigned `xtrop
    let us ← Cash.resolveUnfold (ds.map (·.getElems) |>.getD #[])
    let proof ← proveMeta hook config onlyTk.isNone (← g.getType) k args us
    g.assign proof
    replaceMainGoal []

@[tactic xtropTac]
public def evalXTrop : Tactic := evalXTropWith {}

end

end OAI.NumberTheory.RankCircuits.Tropic.X
