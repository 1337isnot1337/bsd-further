/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public meta import Lean.Elab.Tactic.Rewrite
public meta import Lean.Meta.DiscrTree
public meta import Lean.Meta.Tactic.Simp.Types

/-!
Syntax-directed tactic for typing side conditions. See `OAI.NumberTheory.BSD.RADCOM.Tactic.Wt`.
-/

public meta section
open Lean Meta

namespace OAI.NumberTheory.BSD.RADCOM.Wt

/-! ## Rules -/

inductive Relation
| le
| mem
deriving BEq, Inhabited, Hashable

/-- Summary of syntactic conclusions recognized. -/
inductive View
| eq (x y : Expr)
| rel (r : Relation) (x y : Expr)
| iff (p q : Expr)
| other
deriving Inhabited

def view (e : Expr) : View :=
  match_expr e with
  | Eq _ x y => .eq x y
  | LE.le _ _ x y => .rel .le x y
  | Membership.mem _ _ _ y x => .rel .mem x y
  | Iff p q => .iff p q
  | _ => .other

inductive Use
| rewrite | rev | iff | left (r : Relation) | backward
deriving BEq, Inhabited, Hashable

/-- Piece of conclusion to match for this use of a rule. -/
def keyOf (u : Use) (concl : Expr) : Expr :=
  match u, view concl with
  | .rewrite, .eq x _ | .rev, .eq _ x | .iff, .iff x _ | .left _, .rel _ x _ => x
  | _, _ => concl.cleanupAnnotations

def uses (concl : Expr) (isLocal : Bool) : List Use :=
  match view concl with
  | .eq .. => if isLocal then [.rewrite, .rev] else [.rewrite]
  | .rel r .. => [.backward, .left r]
  | .iff .. => if isLocal then [] else [.iff]
  | .other => [.backward]

/-- Global theorem, or local with proof expr. -/
inductive Origin
| global (name : Name)
| hyp (proof : Expr)
deriving BEq, Inhabited

structure Rule where
  origin : Origin
  priority : Nat
deriving BEq, Inhabited

structure Entry where
  name : Name
  prio : Nat
  rules : Array (Use × Array DiscrTree.Key)
  deriving Inhabited

abbrev Global := Std.HashMap Use (DiscrTree Rule)

initialize ext : SimpleScopedEnvExtension Entry Global ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun g e =>
      e.rules.foldl (init := g) fun g (u,path) =>
        g.insert u <| (g.getD u {}).insertKeyValue path ⟨.global e.name,e.prio⟩
    exportEntry? := fun _ e =>
      if isPrivateName e.name then ⟨none, none, some e⟩ else .uniform (some e)
  }

/-- Discrimination tree config. Avoid reducing projections so keys with projection
heads are still found even if applied to constructors. -/
def idxCfg (cfg : Config) : Config :=
  { cfg with transparency := .reducible, proj := .no }

private def ruleTelescope (name : Name) : MetaM (Array Expr × Array BinderInfo × Expr) := do
  let type := (← getAsyncConstInfo name).sig.get.type
  unless ← isProp type do throwError "expected proposition"
  forallMetaTelescope type

private def ruleAttr {α : Type} (name : Name) (kind : AttributeKind) (act : MetaM α) : AttrM α :=
  MetaM.run' <| withExporting (isExporting := kind != .local && !isPrivateName name) act

def add (name : Name) (stx : Syntax) (kind : AttributeKind) : AttrM Unit := do
  let priority ← getAttrParamOptPrio stx[1]
  let entries ← ruleAttr name kind do
    let (_, _, concl) ← ruleTelescope name
    withConfig idxCfg do
      (uses concl false).toArray.filterMapM fun u => do
        let path ← DiscrTree.mkPath (keyOf u concl)
        -- avoid forward chaining with e.g. reflexivity
        return if (u matches .left _) && path == #[.star] then none else some (u, path)
  ext.add ⟨name, priority, entries⟩ kind

initialize
  registerBuiltinAttribute {
    name := `wt
    descr := "typing rule"
    applicationTime := .afterCompilation
    add := add
  }

initialize registerTraceClass `OAI.NumberTheory.BSD.RADCOM.wt

/-! ## Matching -/

def matchesDefEq (x y : Expr) : MetaM Bool :=
  checkpointDefEq (mayPostpone := false) (isDefEq x y)

private def ruleExpr : Origin → MetaM Expr
  | .global name => mkConstWithFreshMVarLevels name
  | .hyp f => pure f

private def typeOfRule (f : Expr) : MetaM Expr := do instantiateMVars (← inferType f)

/-- Match a rule against `target`. No remaining metavariables allowed in discharge requests. -/
def matchRule {m : Type → Type} [Monad m] [MonadLiftT MetaM m]
    (discharge : Expr → m (Option Expr))
    (u : Use) (r : Rule) (target : Expr) :
    m (Option (Expr × Expr)) := do
  let f ← liftMetaM (ruleExpr r.origin)
  let (xs, infos, concl) ← liftMetaM <| do forallMetaTelescope (← typeOfRule f)
  -- Ensure a rewrite-key match really compares sides in the right
  -- shape (even before instantiating the pattern metavariables).
  if (u == .rewrite || u == .rev) && !(view concl matches .eq ..) then return none
  if u == .iff && !(view concl matches .iff ..) then return none
  unless ← liftM (matchesDefEq (keyOf u concl) target) do return none
  for x in xs, info in infos do
    if ← liftMetaM x.mvarId!.isAssigned then continue
    let ty ← liftMetaM (typeOfRule x)
    if ← liftMetaM (hasAssignableMVar ty) then return none
    let proof? ←
      if info.isInstImplicit then liftMetaM (LOption.toOption <$> trySynthInstance ty)
      else if ← liftMetaM (isProp ty) then discharge ty
      else return none
    let some proof := proof? | return none
    unless ← liftM (matchesDefEq x proof) do return none
  let proof ← liftMetaM (instantiateMVars (mkAppN f xs))
  if ← liftMetaM (hasAssignableMVar proof) then return none
  return some (← liftMetaM (instantiateMVars concl), proof)

def globalRules (u : Use) (key : Expr) : MetaM (Array Rule) := do
  let some dt := (ext.getState (← getEnv))[u]? | return #[]
  let rs ← withConfig idxCfg <| dt.getMatch key
  return rs.mergeSort fun a b => a.priority ≥ b.priority

def iffResult? (goal : Expr) : MetaM (Option (Expr × Expr)) := do
  (← globalRules .iff goal).findSomeM? fun r => do
    let some (ty, pf) ← matchRule (fun _ => pure none) .iff r goal | return none
    let .iff _ dst := view ty | return none
    return some (dst, pf)

/-- Lightweight index for local hypotheses by head only. This limits work spent on large
hypotheses. Rules with variable head are intentionally ignored. -/
abbrev Locals := Std.HashMap (Use × DiscrTree.Key) (List Rule)

def localKey (expr : Expr) : MetaM DiscrTree.Key := do
  return (← withConfig idxCfg <| DiscrTree.getMatchKeyRootFor expr).1


/-- Decompose assumptions by forward rules (e.g., projections).
    Only head-symbol indexing: use when the matched premise has a distinctive head. -/
structure ForwardRule where
  name : Name
  /-- Number of binders preceding the premise. -/
  arity : Nat
deriving BEq, Inhabited

abbrev ForwardKey := DiscrTree.Key
abbrev ForwardDB := Std.HashMap ForwardKey (List ForwardRule)

initialize forwardExt : SimpleScopedEnvExtension (ForwardKey × ForwardRule) ForwardDB ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun db (k,r) => db.alter k fun rs? =>
      let rs := rs?.getD []
      if rs.contains r then rs? else some (r :: rs)
    exportEntry? := fun _ e =>
      if isPrivateName e.2.name then ⟨none, none, some e⟩ else .uniform (some e)
  }

def forwardEntry (name : Name) : MetaM (ForwardKey × ForwardRule) := do
  let (xs, infos, _) ← ruleTelescope name
  for x in xs, info in infos, i in [:xs.size] do
    if info.isExplicit then
      let premise ← inferType x
      if ← isProp premise then return (← localKey premise, ⟨name, i⟩)
  throwError "expected explicit premise"

initialize
  registerBuiltinAttribute {
    name := `wt_fwd
    descr := "typing: decompose hypotheses"
    applicationTime := .afterCompilation
    add := fun name _ kind => do
      forwardExt.add (← ruleAttr name kind (forwardEntry name)) kind
  }

/-- Match e.g. a projection rule on premise t. No TC synthesis. -/
def matchForward? (rule : ForwardRule) (t pf : Expr) : MetaM (Option (Expr × Expr)) := do
  let f ← mkConstWithFreshMVarLevels rule.name
  let (xs,_,ty) ← forallMetaBoundedTelescope (← inferType f) rule.arity
  let .forallE _ dom body _ := ty.cleanupAnnotations | return none
  unless ← matchesDefEq dom t do return none
  let f ← instantiateMVars (mkAppN f xs)
  if ← hasAssignableMVar f then return none
  return some ((← instantiateMVars body).instantiate1 pf, .app f pf)

def addLocal (db : Locals) (type : Expr) (proof : Expr) : MetaM Locals :=
  forallTelescope type fun xs body => go 8 db xs body (mkAppN proof xs) false
where
  save (db : Locals) (xs : Array Expr) (body pf : Expr) (expanded : Bool) : MetaM Locals := do
    let pf ← if expanded then mkLambdaFVars xs pf else pure proof
    let rule : Rule := ⟨.hyp pf, 1000⟩
    (uses body true).foldlM (init := db) fun db u => do
      -- In reverse only use ground equalities to control expansion.
      if u == .rev && !xs.isEmpty then return db
      let k ← localKey (keyOf u body)
      if let .fvar id _ := k then
        if xs.contains (.fvar id) then return db
      return db.alter (u,k) fun rs? => some (rule :: rs?.getD [])
  go (fuel : Nat) (db : Locals) (xs : Array Expr) (body pf : Expr)
      (expanded : Bool) : MetaM Locals := do
    let t := body.cleanupAnnotations
    if let f+1 := fuel then
      if let some (p, q) := t.and? then
        let db ← go f db xs p (mkApp3 (mkConst ``And.left) p q pf) true
        return ← go f db xs q (mkApp3 (mkConst ``And.right) p q pf) true
      if t.isForall then
        return ← forallTelescope t fun ys u => go f db (xs ++ ys) u (mkAppN pf ys) true
      if let some (q,iffPf) ← iffResult? t then
        return ← go f db xs q (mkApp4 (mkConst ``Iff.mp) t q iffPf pf) true
      let db ← save db xs body pf expanded
      let ext := forwardExt.getState (← getEnv)
      if ext.isEmpty then return db
      return ← (ext.getD (← localKey t) []).foldlM (init := db) fun db rule => do
        let some (q, h) ← matchForward? rule t pf | return db
        go f db xs q h true
    if t.isForall then return db
    save db xs body pf expanded

def gather : MetaM Locals := do
  (← getLCtx).foldlM (init := {}) fun db decl => do
    if decl.isImplementationDetail then return db
    let t ← instantiateMVars decl.type
    if ← isProp t then addLocal db t decl.toExpr else pure db

/-! ## Search

Orient equations, both rules and hypotheses, to give a quick normalizer where one
is available (the main application is arrow endpoints and strict tensor associativity).
In a second pass, if necessary, also try short local chains in either direction.

Matching in the main search is modulo definitional equality at `instances` transparency
(after discrimination tree selection), using a normalized query as fallback. This trades
completeness for predictability and speed. In particular, there's no preprocessing or
saturation of the *whole* local context under all the rules.
-/

structure Ctx where
  slow : Bool
  depth : Nat := 0
  locals : Locals

structure Cache where
  solves : Std.HashMap Expr (Option Expr) := {}
  norms  : Std.HashMap Expr Simp.Result := {}
  bounds : Std.HashMap (DiscrTree.Key × Expr) (Option Expr) := {}
  nodes  : Nat := 0
deriving Inhabited

abbrev M := ReaderT Ctx (StateRefT Cache MetaM)

/-- Give up to avoid very sprawling or deep searches. -/
def cutoff : M Bool := do
  if (← read).depth > 64 || (← get).nodes >= (if (← read).slow then 1024 else 512) then
    trace[OAI.NumberTheory.BSD.RADCOM.wt] "cutoff"
    return true
  checkSystem "wt"
  modify fun c => {c with nodes := c.nodes + 1}
  return false

def rules (u : Use) (key : Expr) : M (Array Rule) := do
  let hs := ((← read).locals.getD (u,← localKey key) []).toArray
  let gs ← globalRules u key
  return if u == .rewrite then gs ++ hs else hs ++ gs

/-- Consider an application's explicit nondependent arguments for normalization.
Here we need to reveal through local lets and abbreviations; we retain projection heads.
-/
def appView (e : Expr) : MetaM Expr := do
  -- Avoid exposing projection redexes; look through local lets.
  withConfig idxCfg <| DiscrTree.reduceDT e true

def changeable (info : FunInfo) (i : Nat) : Bool :=
  info.paramInfo[i]?.any fun p => p.binderInfo.isExplicit && !p.hasFwdDeps && !p.isProp

def deeper {α : Type} (x : M α) : M α := withIncRecDepth do
  withReader (fun c => {c with depth := c.depth + 1}) x

private def scopedCache {α : Type} (act : M α) : M α := do
  let cache ← get
  let result ← act
  modify fun c => { cache with nodes := c.nodes }
  return result

private def memo {α : Type} (start : α) (lookup : Cache → Option α)
    (save : α → Cache → Cache) (act : M α) : M α := do
  if let some r := lookup (← get) then return r
  if ← cutoff then return start
  modify (save start)
  let r ← deeper act
  modify (save r)
  return r

/-- Take one nontrivial left-to-right rewrite at the head. -/
def rewriteHead? (discharge : Expr → M (Option Expr)) (e : Expr) : M (Option Simp.Result) := do
  (← rules .rewrite e).findSomeM? fun rule => do
    let some (ty, pf) ← matchRule discharge .rewrite rule e | return none
    let .eq _ y := view ty | return none
    if y == e then return none
    trace[OAI.NumberTheory.BSD.RADCOM.wt] "normalizing {e} to {y}"
    return some { expr := y, proof? := some pf }

/-- Try rewriting a strict application prefix. -/
def prefixChange (discharge : Expr → M (Option Expr)) (e : Expr) : M (Option Simp.Result) := do
  let mut p := e
  let mut args := []
  while p.isApp do
    args := p.appArg! :: args
    p := p.appFn!.consumeMData
    if let some ch ← rewriteHead? discharge p then
      return some (← ch.addExtraArgs args.toArray)
  return none

/-- Normalize terms by equality rules (unconditional or via discharger). Matching at the
head first; recurse on explicit nondependent arguments as needed. -/
partial def normalize (discharge : Expr → M (Option Expr)) (e : Expr) : M Simp.Result := do
  let start := { expr := e : Simp.Result }
  memo start (fun c => c.norms[e]?) (fun r c => { c with norms := c.norms.insert e r }) do
    let finish (ch : Simp.Result) : M Simp.Result := do
      return ← ch.mkEqTrans (← normalize discharge ch.expr)
    if let some ch ← rewriteHead? discharge e then return ← finish ch
    let t ← appView e
    if (← read).slow then
      for p in (if t == e then [e] else [e, t]) do
        if let some ch ← prefixChange discharge p then return ← finish ch
    -- Prefer normalizing under the binder to eta-reducing an explicit
    -- lambda. No new assumptions; preserve cache discipline.
    let l := if e.consumeMData.isLambda then e.consumeMData else t
    if let .lam n ty body bi := l then
      return ← withLocalDecl n bi ty fun x => do
        let e0 := body.instantiate1 x
        let ch ← scopedCache (normalize discharge e0)
        if e0 == ch.expr then return start
        return ← ch.addLambdas #[x]
    unless t.isApp do return start
    let args := t.getAppArgs
    let info ← getFunInfoNArgs t.getAppFn args.size
    -- Extend the equality of partial applications one argument at a time.
    -- Only explicit, nondependent data arguments can change.
    let mut cur : Simp.Result := { expr := t.getAppFn }
    for arg in args, i in [:args.size] do
      let ch : Simp.Result ←
        if changeable info i then normalize discharge arg else pure { expr := arg }
      cur ← Simp.mkCongr cur ch
    if cur.expr == t || cur.expr == e then return start
    finish cur

def eqByCongr (solve : Expr → M (Option Expr)) (x y : Expr) : M (Option Expr) := do
  let x ← appView x
  let y ← appView y
  unless x.isApp && x.getAppFn == y.getAppFn && x.getAppNumArgs == y.getAppNumArgs do
    return none
  let info ← getFunInfoNArgs x.getAppFn x.getAppNumArgs
  let mut cur : Simp.Result := { expr := x.getAppFn }
  for a in x.getAppArgs, b in y.getAppArgs, i in [:x.getAppNumArgs] do
    if ← matchesDefEq a b then
      cur ← Simp.mkCongrFun cur a
      continue
    unless changeable info i do return none
    unless ← matchesDefEq (← inferType a) (← inferType b) do return none
    let some pf ← solve (← mkEq a b) | return none
    cur ← Simp.mkCongr cur { expr := b, proof? := some pf }
  return some (← cur.getProof)

/-- Slow fallback per side of equality. -/
def eqByStep (solve : Expr → M (Option Expr)) (x y : Expr) (rev : Bool) :
    M (Option Expr) := do
  let u := if rev then Use.rev else Use.rewrite
  (← rules u x).findSomeM? fun rule => do
    let some (ty, pf) ← matchRule solve u rule x | return none
    let .eq a b := view ty | return none
    let some tail ← solve (← mkEq (if rev then a else b) y) | return none
    let step ← if rev then mkEqSymm pf else pure pf
    return some (← mkEqTrans step tail)

/-- Solving under binders: keep current cache (so may miss proofs using
new assumptions), but don't let cache entries escape. -/
def solveForall (solve : Expr → M (Option Expr)) (goal : Expr) : M (Option Expr) :=
  forallTelescope goal fun xs body => do
    let locals ← xs.foldlM (init := (← read).locals) fun db x => do
      let ty ← inferType x
      if ← isProp ty then addLocal db ty x else pure db
    let pf? ← scopedCache (withReader ({ · with locals }) (solve body))
    pf?.mapM fun pf => liftMetaM (mkLambdaFVars xs pf)

/-- Bottom-up bound inference for inclusions, to aid when the RHS bound isn't
in the syntactic form expected by a rule. Given head symbol `k` and `x`,
look for a `y` with head `k` such that we "expect" `x ≤ y`. Greedy,
ignoring side conditions. Used only as a hint. -/
partial def guessBound (k : DiscrTree.Key) (x : Expr) : M (Option Expr) := do
  if (← localKey x) == k then return some x
  memo none (fun c => c.bounds[(k, x)]?)
      (fun r c => { c with bounds := c.bounds.insert (k, x) r }) do
    (← rules (.left .le) x).findSomeM? fun rule => do
      let f ← ruleExpr rule.origin
      let (xs, _, ty) ← forallMetaTelescope (← typeOfRule f)
      let .rel .le a b := view ty | return none
      unless ← matchesDefEq a x do return none
      if ← hasAssignableMVar (← instantiateMVars b) then
        -- Infer missing parameters from bound guesses on hypotheses
        for m in xs do
          let .rel .le c d := view (← typeOfRule m) | continue
          if (← hasAssignableMVar d) && !(← hasAssignableMVar c) then
            if let some e ← guessBound k c then discard <| matchesDefEq d e
      let b ← instantiateMVars b
      if ← hasAssignableMVar b then return none
      guessBound k b

/-- Join the two normalization proofs by transitivity. For a guessed bound the
normal forms must coincide. For an equation we can also prove the middle equality. -/
def eqByNormalization (solve : Expr → M (Option Expr)) (x y : Expr)
    (solveMiddle : Bool := false) : M (Option Expr) := do
  let l ← normalize solve x
  let r ← normalize solve y
  -- Chain x = x' = y' = y without rewriting the proposition x = y.
  let mut chain := l
  unless ← matchesDefEq l.expr r.expr do
    if !solveMiddle || (l.expr == x && r.expr == y) then return none
    -- Recursive subgoals can leave temporary failures even when the middle proof succeeds.
    -- Keep the cost of the search, but do not expose its cache to other goals.
    let some h ← scopedCache (solve (← mkEq l.expr r.expr)) | return none
    chain ← l.mkEqTrans { expr := r.expr, proof? := some h }
  let eq ← chain.mkEqTrans (← r.mkEqSymm y)
  return some (← eq.getProof)

/-- Given `h : R x u` and goal `R x y`, reduce the goal to `u ≤ y` by transitivity.
Try the instance before recursing, as an arbitrary membership need not respect order. -/
def mkChain? (goal : Expr) (r : Relation) (x y h : Expr) : MetaM (Option (Expr × Expr)) :=
  observing? do
    let rel := goal.appFn!.cleanupAnnotations.appFn!
    -- Membership.mem takes the container first.
    let rel ← if r == .mem then whnfD (← mkAppM ``flip #[rel]) else pure rel
    -- Let Trans.trans infer u from h in the goal's relation. In particular,
    -- h : x ∈ U.sg can supply the cut U when the goal is x ∈ V.
    let le ← mkAppOptM ``LE.le #[← inferType y, none]
    let step ← mkAppOptM ``Trans.trans
      #[none, none, none, rel, le, rel, none, x, none, y, h]
    -- The remaining premise of Trans.trans h is exactly u ≤ y.
    return ((← inferType step).bindingDomain!, step)

/-- For a goal `x ≤ y` and `h : y = z`, prove `x ≤ z` and substitute in `x ≤ ·`. -/
def solveAtBound (solve : Expr → M (Option Expr)) (goal z h : Expr) : M (Option Expr) := do
  (← solve (mkApp goal.appFn! z)).mapM fun hz =>
    liftMetaM <| mkAppOptM ``Eq.substr #[none, goal.appFn!, z, goal.appArg!, h, hz]

def searchStep (solve : Expr → M (Option Expr)) (goal : Expr) : M (Option Expr) := do
  if goal.isForall then return ← solveForall solve goal
  if let some (q, iffPf) ← iffResult? goal then
    if let some pf ← solve q then return some (mkApp4 (mkConst ``Iff.mpr) goal q iffPf pf)
  let v := view goal

  -- When a bound is written in another form, first try inferring it
  -- from the LHS to avoid exploring many inapplicable decompositions.
  if (← read).slow then
    if let .rel .le x y := v then
      if let some z ← guessBound (← localKey y) x then
        if y != z then
          trace[OAI.NumberTheory.BSD.RADCOM.wt] "bound guess {z}"
          if let some h ← eqByNormalization solve y z then
            if let some pf ← solveAtBound solve goal z h then return some pf

  unless v matches .eq .. do
    -- Backward rules, hypotheses then global
    for rule in ← rules .backward goal do
      if let some (_,pf) ← matchRule solve .backward rule goal then return some pf

  if let some (p, q) := goal.and? then
    let some hp ← solve p | return none
    return (← solve q).map (mkApp4 (mkConst ``And.intro) p q hp)
  if goal.isConstOf ``True then return some (mkConst ``True.intro)

  match v with
  | .eq x y =>
    if ← matchesDefEq x y then return some (← mkEqRefl x)
    if let some h ← eqByNormalization solve x y (solveMiddle := true) then return some h
  | .rel r x y =>
    for rule in ← rules (.left r) x do
      let some (_, h) ← matchRule solve (.left r) rule x | continue
      let some (bound, step) ← mkChain? goal r x y h | continue
      if let some hu ← solve bound then return some (mkApp step hu)
  | _ => pure ()

  -- A rule may also rewrite the whole proposition, even an equation.
  let ch ← normalize solve goal
  if let some h := ch.proof? then
    if let some pf ← solve ch.expr then return some (← mkEqMPR h pf)

  unless (← read).slow do return none
  match v with
  | .eq x y =>
    for rev in [false, true] do
      if let some pf ← eqByStep solve x y rev then return some pf
      if let some pf ← eqByStep solve y x rev then return some (← mkEqSymm pf)
      if !rev then
        if let some pf ← eqByCongr solve x y then return some pf
    return none
  | .rel .le x y => (← solve (← mkEq y x)).bindM (solveAtBound solve goal x)
  | _ => return none

partial def search (goal : Expr) : M (Option Expr) := do
  let goal := goal.cleanupAnnotations
  memo none (fun c => c.solves[goal]?) (fun r c => { c with solves := c.solves.insert goal r }) do
    trace[OAI.NumberTheory.BSD.RADCOM.wt] "{(← read).depth - 1} solve {goal}"
    searchStep search goal

def prove? (goal : Expr) : MetaM (Option Expr) := do
  let goal := (← instantiateMVars goal).cleanupAnnotations
  withNewMCtxDepth <| withConfig (fun _ => {transparency := .instances}) do
    if let .eq x y := view goal then
      if ← matchesDefEq x y then return some (← mkEqRefl x)
    let locals ← gather
    for slow in [false,true] do
      if let some pf ← ((search goal).run {slow, locals}).run' {} then
        let pf ← instantiateMVars pf
        if ← hasAssignableMVar pf then throwError "wt: unresolved metavariable"
        unless ← isDefEqD (← inferType pf) goal do throwError "wt: type mismatch"
        unless ← processPostponed false do return none
        return some pf
    return none

def run (goal : MVarId) : MetaM Unit := goal.withContext do
  goal.checkNotAssigned `wt
  let some pf ← prove? (← goal.getType) | throwTacticEx `wt goal "couldn't establish typing"
  unless ← goal.checkedAssign pf do throwTacticEx `wt goal "assignment check"

open Lean.Elab.Tactic in
/-- Tries to solve a typing goal (mainly for BSD Sheet calculus).
See `OAI.NumberTheory.BSD.RADCOM.Tactic.Wt` for usage. -/
elab &"wt" : tactic => liftMetaFinishingTactic run

end OAI.NumberTheory.BSD.RADCOM.Wt
