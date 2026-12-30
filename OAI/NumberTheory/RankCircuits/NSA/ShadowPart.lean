/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.StdPart
public meta import Lean

public section
namespace OAI.NumberTheory.RankCircuits.NSA

/-- Only the numerator needs a standard part when the denominator is embedded exactly. -/
theorem HasSt.div_up {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
    {x : K} {a : ℝ} (h : HasSt x a) (b : ℝ) : HasSt (x / EmbedStd.up b) (a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← EmbedStd.inv]
  exact h.mul (.of_up _)

meta section
open Lean Meta Elab Tactic

namespace ShadowPart

private def closed (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "unexpected metavariable"
  return e

private def head (e : Expr) : Expr := e.consumeMData.headBeta.consumeMData

private def isReal (t : Expr) : Bool := t.consumeMData.isConstOf ``Real

private structure Ctx where
  K : Expr
  hints : Array (Expr × Expr)

private def mkHint (K h : Expr) : MetaM (Expr × Expr) := do
  let t := head (← closed (← inferType h))
  let h ← if t.isAppOf ``HasSt then pure h else mkAppM ``has_sts #[h]
  let t := head (← closed (← inferType h))
  unless t.isAppOf ``HasSt && (← isDefEq K (t.getArg! 0)) do
    throwError "expected shadow fact K={K} t={t}"
  return (t.appArg!, h)

private def inField (c : Ctx) (n : Name) (args : Array Expr) : MetaM Expr := do
  mkAppM' (← mkAppOptM n #[some c.K]) args

/-- A missing proof means that the entire expression embeds exactly. Only introduce
`HasSt.of_up` when combining it with an approximate representative. -/
private def combine (c : Ctx) (n : Name) (a b : Expr) (x y : Option Expr) :
    MetaM (Option Expr) := do
  if x.isNone && y.isNone then return none
  let left ← x.getDM (inField c ``HasSt.of_up #[a])
  let right ← y.getDM (inField c ``HasSt.of_up #[b])
  return some (← mkAppM n #[left, right])

private abbrev ScalarM := MonadCacheT Expr (Option Expr) MetaM

private partial def shadow (c : Ctx) (e : Expr) : ScalarM (Option Expr) :=
  checkCache (head e) fun _ => Core.withIncRecDepth do
    if c.hints.isEmpty then return none
    let e := head e
    for (a, h) in c.hints do
      if ← withReducibleAndInstances (isDefEq a e) then return some h
    let bin (i j : Expr) (n : Name) (a b : Expr) : ScalarM (Option Expr) := do
      if !isReal i || !isReal j then return none
      combine c n a b (← shadow c a) (← shadow c b)
    let unary (n : Name) (a : Expr) (args : Array Expr := #[]) : ScalarM (Option Expr) := do
      (← shadow c a).mapM fun h => mkAppM n (#[h] ++ args)
    match_expr e with
    | HAdd.hAdd i j _ _ a b => bin i j ``HasSt.add a b
    | HSub.hSub i j _ _ a b => bin i j ``HasSt.sub a b
    | HMul.hMul i j _ _ a b => bin i j ``HasSt.mul a b
    | Min.min i _ a b => bin i i ``HasSt.min a b
    | Max.max i _ a b => bin i i ``HasSt.max a b
    | Neg.neg _ _ a => unary ``HasSt.neg a
    | abs _ _ _ a => unary ``HasSt.abs a
    | HPow.hPow i j _ _ a n =>
      unless isReal i && j.consumeMData.isConstOf ``Nat do return none
      unary ``HasSt.pow a #[n]
    | HDiv.hDiv i j _ _ a b =>
      unless isReal i && isReal j do return none
      if (← shadow c b).isSome then throwError "exact representative needed for divisor"
      unary ``HasSt.div_up a #[b]
    | Inv.inv _ _ a =>
      if (← shadow c a).isSome then throwError "exact representative needed for inverse"
      return none
    | _ => return none

/-- Use the order embedding for exact comparisons and the standard-part laws otherwise. -/
private abbrev PropM := MonadCacheT Expr Expr ScalarM

private partial def prop (c : Ctx) (e : Expr) : PropM Expr :=
  checkCache (head e) fun _ => Core.withIncRecDepth do
    let e := head e
    let refl := mkApp (mkConst ``Iff.rfl) e
    let cmp (t a b : Expr) (exactName approxName : Name) : PropM Expr := do
      if !isReal t then return refl
      if let some h ← combine c approxName a b (← shadow c a) (← shadow c b) then return h
      mkAppM ``Iff.symm #[← inField c exactName #[a, b]]
    let both (n : Name) (p q : Expr) : PropM Expr := do
      mkAppM n #[← prop c p, ← prop c q]
    if let .forallE _ d b _ := e then
      if !b.hasLooseBVars && (← isProp d) then return ← both ``imp_congr d b
      return refl
    match_expr e with
    | And p q => both ``and_congr p q
    | Or p q => both ``or_congr p q
    | Iff p q => both ``iff_congr p q
    | Not p => mkAppM ``not_congr #[← prop c p]
    | Eq t a b => cmp t a b ``EmbedStd.eq ``HasSt.eq
    | Ne t a b =>
      unless isReal t do return refl
      mkAppM ``not_congr #[← cmp t a b ``EmbedStd.eq ``HasSt.eq]
    | LE.le t _ a b => cmp t a b ``EmbedStd.le ``HasSt.le
    | LT.lt t _ a b => cmp t a b ``EmbedStd.lt ``HasSt.lt
    | GE.ge t _ a b => cmp t b a ``EmbedStd.le ``HasSt.le
    | GT.gt t _ a b => cmp t b a ``EmbedStd.lt ``HasSt.lt
    | _ => return refl

private def transform (c : Ctx) (e : Expr) : MetaM (Expr × Expr) := do
  let e ← closed e
  unless ← isProp e do throwError "expected proposition"
  let iff ← closed (← (prop c e).run.run)
  Meta.check iff .default
  let some (p, q) := (← closed (← inferType iff)).iff? | throwError "expected iff"
  unless ← isDefEq e p do throwError "mismatch; check operations/instances"
  -- Rewrite only with the embedding laws. The two low-priority rules identify
  -- residual atoms with standard hyperreals or elements of the residue field.
  let rules := #[``EmbedStd.zero, ``EmbedStd.one, ``EmbedStd.ofNat, ``EmbedStd.natCast,
    ``EmbedStd.intCast, ``EmbedStd.ratCast, ``EmbedStd.neg, ``EmbedStd.inv, ``EmbedStd.abs,
    ``EmbedStd.add, ``EmbedStd.sub, ``EmbedStd.mul, ``EmbedStd.div, ``EmbedStd.pow,
    ``EmbedStd.min, ``EmbedStd.max]
  let thms ← rules.foldlM (fun (s : SimpTheorems) n => s.addConst n) {}
  let thms ← thms.addConst ``EmbedStd.hyper (prio := 0)
  let thms ← thms.addConst ``EmbedStd.residue (prio := 0)
  let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp q ctx
  return (r.expr, ← mkEqTrans (← mkAppM ``propext #[iff]) (← r.getProof))

end ShadowPart

scoped syntax (name := shadowPartTac)
  &"shadow_part" ppSpace term:max (" [" term,* "]")? (" at " ident)?
  : tactic

open ShadowPart in
@[tactic shadowPartTac]
def evalShadowPart : Tactic
  | `(tactic| shadow_part $K $[[$hs,*]]? $[at $x]?) => withMainContext do
    let field ← closed (← runTermElab (Term.elabType K))
    let hints ← ((hs.map (·.getElems)).getD #[]).mapM fun h => do
      mkHint field (← closed (← elabTerm h none))
    let c : Ctx := ⟨field, hints⟩
    let hyp ← x.mapM (getFVarId ·)
    liftMetaTactic fun g => do
      g.checkNotAssigned `shadow_part
      match hyp with
      | some i =>
        let (t, h) ← transform c (← i.getType)
        return [(← g.replaceLocalDecl i t h).mvarId]
      | none =>
        let (t, h) ← transform c (← g.getType)
        return [← g.replaceTargetEq t h]
  | _ => throwUnsupportedSyntax

end
end OAI.NumberTheory.RankCircuits.NSA
