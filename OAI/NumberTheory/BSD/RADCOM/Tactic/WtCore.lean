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
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Eq 3 then
    .eq e.appFn!.appArg! e.appArg!
  else if e.isAppOfArity ``LE.le 4 then
    .rel .le e.appFn!.appArg! e.appArg!
  else if e.isAppOfArity ``Membership.mem 5 then
    .rel .mem e.appArg! e.appFn!.appArg!
  else if e.isAppOfArity ``Iff 2 then
    .iff e.appFn!.appArg! e.appArg!
  else .other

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

def add (name : Name) (stx : Syntax) (kind : AttributeKind) : AttrM Unit := do
  let priority ← getAttrParamOptPrio stx[1]
  let entries ← MetaM.run' <| withExporting (isExporting := kind != .local && !isPrivateName name) do
    let type := (← getAsyncConstInfo name).sig.get.type
    unless ← isProp type do throwError "expected proposition"
    let (_,_,concl) ← forallMetaTelescope type
    let us := uses concl false
    withConfig idxCfg do
      us.toArray.filterMapM fun u => do
        let path ← DiscrTree.mkPath (keyOf u concl)
        -- avoid forward chaining with e.g. reflexivity
        if let .left _ := u then
          if path == #[.star] then return none
        return some (u,path)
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

/-- Match a rule against `target`. No remaining metavariables allowed in discharge requests. -/
def matchRule {m : Type → Type} [Monad m] [MonadLiftT MetaM m]
    (discharge : Expr → m (Option Expr))
    (u : Use) (r : Rule) (target : Expr) :
    m (Option (Expr × Expr)) := do
  let f ← liftM (m := MetaM) <| match r.origin with
    | .global name => mkConstWithFreshMVarLevels name
    | .hyp f => pure f
  let (xs,infos,concl) ← liftM (m := MetaM) <| do forallMetaTelescope (← instantiateMVars (← inferType f))
  -- Ensure a rewrite-key match really compares sides in the right
  -- shape (even before instantiating the pattern metavariables).
  if (u == .rewrite || u == .rev) && !(view concl matches .eq ..) then return none
  if u == .iff && !(view concl matches .iff ..) then return none
  unless ← liftM (matchesDefEq (keyOf u concl) target) do return none
  for x in xs, info in infos do
    if ← liftM (m := MetaM) x.mvarId!.isAssigned then continue
    let ty ← liftM (m := MetaM) <| do instantiateMVars (← inferType x)
    if ← liftM (hasAssignableMVar ty) then return none
    let proof? ←
      if info.isInstImplicit then
        liftM (m := MetaM) <| do
          if let .some inst ← trySynthInstance ty then return some inst else return none
      else if ← liftM (isProp ty) then
        discharge ty
      else return none
    let some proof := proof? | return none
    unless ← liftM (matchesDefEq x proof) do return none
  liftM (m := MetaM) <| do
    let proof ← instantiateMVars (mkAppN f xs)
    if ← hasAssignableMVar proof then return none
    return some (← instantiateMVars concl, proof)

def globalRules (u : Use) (key : Expr) : MetaM (Array Rule) := do
  let some dt := (ext.getState (← getEnv))[u]? | return #[]
  let rs ← withConfig idxCfg <| dt.getMatch key
  return rs.mergeSort fun a b => a.priority ≥ b.priority

def iffResult? (goal : Expr) : MetaM (Option (Expr × Expr)) := do
  for r in ← globalRules .iff goal do
    if let some (ty,pf) ← matchRule (fun _ => pure none) .iff r goal then
      if let .iff _ dst := view ty then
        return some (dst, pf)
  return none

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
  let type := (← getAsyncConstInfo name).sig.get.type
  unless ← isProp type do throwError "expected proposition"
  let (xs,infos,_) ← forallMetaTelescope type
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
      let e ← MetaM.run' <|
        withExporting (isExporting := kind != .local && !isPrivateName name)
          (forwardEntry name)
      forwardExt.add e kind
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
    let rule : Rule := { origin := .hyp
                          (← if expanded then mkLambdaFVars xs pf else pure proof)
                         priority := 1000 }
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
      if t.isAppOfArity ``And 2 then
        let p := t.appFn!.appArg!
        let q := t.appArg!
        let db ← go f db xs p (mkApp3 (mkConst ``And.left) p q pf) true
        return ← go f db xs q (mkApp3 (mkConst ``And.right) p q pf) true
      if t.isForall then
        return ← forallTelescope t fun ys u => go f db (xs ++ ys) u (mkAppN pf ys) true
      if let some (q,iffPf) ← iffResult? t then
        return ← go f db xs q (mkApp4 (mkConst ``Iff.mp) t q iffPf pf) true
      let db ← save db xs body pf expanded
      let ext := forwardExt.getState (← getEnv)
      if ext.isEmpty then return db
      let mut db := db
      for rule in ext.getD (← localKey t) [] do
        if let some (q,h) ← matchForward? rule t pf then
          db ← go f db xs q h true
      return db
    if t.isForall then return db
    save db xs body pf expanded

def gather : MetaM Locals := do
  (← getLCtx).foldlM (init := {}) fun db decl => do
    if decl.isImplementationDetail then return db
    let t ← instantiateMVars decl.type
    unless ← isProp t do return db
    addLocal db t decl.toExpr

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
  if h : i < info.paramInfo.size then
    let p := info.paramInfo[i]
    p.binderInfo.isExplicit && !p.hasFwdDeps && !p.isProp
  else false

def deeper {α : Type} (x : M α) : M α := withIncRecDepth do
  withReader (fun c => {c with depth := c.depth + 1}) x

/-- Take one nontrivial left-to-right rewrite at the head. -/
def rewriteHead? (discharge : Expr → M (Option Expr)) (e : Expr) : M (Option Simp.Result) := do
  for rule in ← rules .rewrite e do
    let some (ty, pf) ← matchRule discharge .rewrite rule e | continue
    let .eq _ y := view ty | continue
    if y == e then continue
    trace[OAI.NumberTheory.BSD.RADCOM.wt] "normalizing {e} to {y}"
    return some { expr := y, proof? := some pf }
  return none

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
  if let some r := (← get).norms[e]? then return r
  let start := { expr := e : Simp.Result }
  if ← cutoff then return start
  modify fun c => {c with norms := c.norms.insert e start}
  let r ← deeper do
    if let some ch ← rewriteHead? discharge e then
      return ← ch.mkEqTrans (← normalize discharge ch.expr)
    let t ← appView e
    if (← read).slow then
      if let some ch ← prefixChange discharge e then
        return ← ch.mkEqTrans (← normalize discharge ch.expr)
      if t != e then
        if let some ch ← prefixChange discharge t then
          return ← ch.mkEqTrans (← normalize discharge ch.expr)
    -- Prefer normalizing under the binder to eta-reducing an explicit
    -- lambda. No new assumptions; preserve cache discipline.
    let l := if e.consumeMData.isLambda then e.consumeMData else t
    if let .lam n ty body bi := l then
      return ← withLocalDecl n bi ty fun x => do
        let cache ← get
        let e0 := body.instantiate1 x
        let ch ← normalize discharge e0
        modify fun c => { cache with nodes := c.nodes }
        if e0 == ch.expr then return start
        return ← ch.addLambdas #[x]
    unless t.isApp do return start
    let f := t.getAppFn
    let args := t.getAppArgs
    let info ← getFunInfoNArgs f args.size
    -- Extend the equality of partial applications one argument at a time.
    -- Only explicit, nondependent data arguments can change.
    let mut cur : Simp.Result := { expr := f }
    for arg in args, i in [:args.size] do
      if changeable info i then
        cur ← Simp.mkCongr cur (← normalize discharge arg)
      else
        cur ← Simp.mkCongrFun cur arg
    if cur.expr == t || cur.expr == e then return start
    return ← cur.mkEqTrans (← normalize discharge cur.expr)
  modify fun c => {c with norms := c.norms.insert e r}
  return r

def eqByCongr (solve : Expr → M (Option Expr)) (x y : Expr) : M (Option Expr) := do
  let x ← appView x
  let y ← appView y
  let f := x.getAppFn
  let ys := y.getAppArgs
  let xs := x.getAppArgs
  unless x.isApp && f == y.getAppFn && xs.size == ys.size do return none
  let info ← getFunInfoNArgs f xs.size
  let mut cur : Simp.Result := { expr := f }
  for a in xs, b in ys, i in [:xs.size] do
    if ← matchesDefEq a b then
      cur ← Simp.mkCongrFun cur a
    else
      unless changeable info i do return none
      unless ← matchesDefEq (← inferType a) (← inferType b) do return none
      let some pf ← solve (← mkEq a b) | return none
      cur ← Simp.mkCongr cur { expr := b, proof? := some pf }
  return some (← cur.getProof)

/-- Slow fallback per side of equality. -/
def eqByStep (solve : Expr → M (Option Expr)) (x y : Expr) (rev : Bool) :
    M (Option Expr) := do
  let u := if rev then Use.rev else Use.rewrite
  for rule in ← rules u x do
    if let some (ty,pf) ← matchRule solve u rule x then
      if let .eq a b := view ty then
        let x' := if rev then a else b
        if let some tail ← solve (← mkEq x' y) then
          let step ← if rev then mkEqSymm pf else pure pf
          return some (← mkEqTrans step tail)
  return none

/-- Solving under binders: keep current cache (so may miss proofs using
new assumptions), but don't let cache entries escape. -/
def solveForall (solve : Expr → M (Option Expr)) (goal : Expr) : M (Option Expr) :=
  forallTelescope goal fun xs body => do
    let mut locals := (← read).locals
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then
        locals ← addLocal locals ty x
    let cache ← get
    let r ← withReader ({ · with locals }) (solve body)
    modify fun c => { cache with nodes := c.nodes }
    let some pf := r | return none
    return some (← mkLambdaFVars xs pf)


/-- Bottom-up bound inference for inclusions, to aid when the RHS bound isn't
in the syntactic form expected by a rule. Given head symbol `k` and `x`,
look for a `y` with head `k` such that we "expect" `x ≤ y`. Greedy,
ignoring side conditions. Used only as a hint. -/
partial def guessBound (k : DiscrTree.Key) (x : Expr) : M (Option Expr) := do
  if (← localKey x) == k then return some x
  if let some y? := (← get).bounds[(k,x)]? then return y?
  if ← cutoff then return none
  modify fun c => {c with bounds := c.bounds.insert (k,x) none}
  let y? ← deeper do
    for rule in ← rules (.left .le) x do
      let f ← match rule.origin with
      | .global name => mkConstWithFreshMVarLevels name
      | .hyp f => pure f
      let (xs,_,ty) ← forallMetaTelescope (← instantiateMVars (← inferType f))
      if let .rel .le a b := view ty then
        if !(← matchesDefEq a x) then continue
        let b ← instantiateMVars b
        if ← hasAssignableMVar b then
          -- Infer missing parameters from bound guesses on hypotheses
          for m in xs do
            let .rel .le c d := view (← instantiateMVars (← inferType m)) | continue
            if (← hasAssignableMVar d) && !(← hasAssignableMVar c) then
              if let some e ← guessBound k c then
                discard <| matchesDefEq d e
        let b ← instantiateMVars b
        if ← hasAssignableMVar b then continue
        if let some y ← guessBound k b then
          return some y
    return none
  modify fun c => {c with bounds := c.bounds.insert (k,x) y?}
  return y?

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
    let cache ← get
    let mid ← solve (← mkEq l.expr r.expr)
    modify fun c => { cache with nodes := c.nodes }
    let some h := mid | return none
    chain ← l.mkEqTrans { expr := r.expr, proof? := some h }
  let eq ← chain.mkEqTrans (← r.mkEqSymm y)
  return some (← eq.getProof)

/-- Given `h : R x u` and goal `R x y`, reduce the goal to `u ≤ y` by transitivity.
Try the instance before recursing, as an arbitrary membership need not respect order. -/
def mkChain? (goal : Expr) (r : Relation) (x y ty h : Expr) : MetaM (Option (Expr × Expr)) :=
  observing? do
    let rel := goal.appFn!.appFn!
    -- Membership.mem takes the container first.
    let rel ← match r with
      | .le => pure rel
      | .mem => whnfD (← mkAppM ``flip #[rel])
    -- A hypothesis may display membership in the underlying carrier of a cut.
    -- Infer the middle term in the goal's relation before looking for its order.
    let u ← mkFreshExprMVar (← inferType y)
    unless ← matchesDefEq (mkApp2 rel x u) ty do failure
    let u ← instantiateMVars u
    if ← hasAssignableMVar u then failure
    let bound ← mkAppM ``LE.le #[u, y]
    let step ← mkAppOptM ``Trans.trans
      #[none, none, none, rel, bound.appFn!.appFn!, rel, none, x, u, y, h]
    return (bound, step)

/-- For a goal `x ≤ y` and `h : y = z`, prove `x ≤ z` and substitute in `x ≤ ·`. -/
def solveAtBound (solve : Expr → M (Option Expr)) (goal z h : Expr) : M (Option Expr) := do
  let p := goal.appFn!
  let some hz ← solve (mkApp p z) | return none
  return some (← mkAppOptM ``Eq.substr #[none, p, z, goal.appArg!, h, hz])

def searchStep (solve : Expr → M (Option Expr)) (goal : Expr) : M (Option Expr) := do
  if goal.isForall then return ← solveForall solve goal
  if let some (q,iffPf) ← iffResult? goal then
    if let some pf ← solve q then
      return some (mkApp4 (mkConst ``Iff.mpr) goal q iffPf pf)


  -- When a bound is written in another form, first try inferring it
  -- from the LHS to avoid exploring many inapplicable decompositions.
  if (← read).slow then
    if let .rel .le x y := view goal then
      if let some z ← guessBound (← localKey y) x then
        if y != z then
          trace[OAI.NumberTheory.BSD.RADCOM.wt] "bound guess {z}"
          if let some h ← eqByNormalization solve y z then
            if let some pf ← solveAtBound solve goal z h then return some pf

  unless (view goal) matches .eq .. do
    -- Backward rules, hypotheses then global
    for rule in ← rules .backward goal do
      if let some (_,pf) ← matchRule solve .backward rule goal then return some pf

  if goal.isAppOfArity ``And 2 then
    let p := goal.appFn!.appArg!
    let q := goal.appArg!
    let some hp ← solve p | return none
    let some hq ← solve q | return none
    return some (mkApp4 (mkConst ``And.intro) p q hp hq)
  if goal.isConstOf ``True then return some (mkConst ``True.intro)

  match view goal with
  | .eq x y =>
    if ← matchesDefEq x y then return some (← mkEqRefl x)
    if let some h ← eqByNormalization solve x y (solveMiddle := true) then return some h
  | .rel r x y =>
    for rule in ← rules (.left r) x do
      let some (ty, h) ← matchRule solve (.left r) rule x | continue
      let some (bound, step) ← mkChain? goal r x y ty h | continue
      if let some hu ← solve bound then
        return some (mkApp step hu)
  | _ => pure ()

  -- A rule may also rewrite the whole proposition, even an equation.
  let ch ← normalize solve goal
  if let some h := ch.proof? then
    if let some endpf ← solve ch.expr then
      return some (← mkEqMPR h endpf)

  if (← read).slow then
    match view goal with
    | .eq x y =>
      for rev in [false, true] do
        if let some pf ← eqByStep solve x y rev then return some pf
        if let some pf ← eqByStep solve y x rev then return some (← mkEqSymm pf)
        if !rev then
          if let some pf ← eqByCongr solve x y then return some pf
    | .rel .le x y =>
      if let some h ← solve (← mkEq y x) then
        return ← solveAtBound solve goal x h
    | _ => pure ()
  return none

partial def search (goal : Expr) : M (Option Expr) := do
  let goal := goal.cleanupAnnotations
  if let some r := (← get).solves[goal]? then return r
  if ← cutoff then return none
  trace[OAI.NumberTheory.BSD.RADCOM.wt] "{(← read).depth} solve {goal}"
  modify fun c => {c with solves := c.solves.insert goal none}
  let r ← deeper (searchStep search goal)
  modify fun c => {c with solves := c.solves.insert goal r}
  return r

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
elab &"wt" : tactic => liftMetaTactic fun g => do
  run g
  return []

end OAI.NumberTheory.BSD.RADCOM.Wt
