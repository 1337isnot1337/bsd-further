/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Inv.Spacing
public import OAI.NumberTheory.EllipticRank.Inv.Palette
public meta import OAI.NumberTheory.EllipticRank.Inv.Pay.Solve

public meta section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Lean Elab Tactic Meta OAI.NumberTheory.RankCircuits.Cash
open Lean.Parser.Tactic

/-- `pay [h, ...]` proves an inequality from the facts `h, ...` and the scale chain
`P.s.sizes`, unfolding `dust`, `fee`, `slack` and `disc`. It compares magnitudes and
falls back on `lcash`. As with `mcash only`, it does not gather facts from ambient locals
unless written `pay * ...`. The local variable `P` must be named literally. -/
syntax (name := tacticPay) &"pay" (" *")? (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| pay $[*%$a]? $[[$hs,*]]? $[unfold [$us,*]]?) =>
    closeMainGoalUsing ``tacticPay fun goal _ => do
      let sizes ← `(Scale.sizes (Palette.s $(mkIdent `P)))
      let facts ← (#[sizes] ++ (hs.map (·.getElems)).getD #[]).mapM fun t => elabTerm t none
      let facts ← facts.mapM instantiateMVars
      let ds := #[``Scale.dust, ``Scale.fee, ``Scale.slack, ``Scale.disc].map mkIdent
      let un ← resolveUnfold (ds ++ (us.map (·.getElems)).getD #[])
      let goal ← instantiateMVars goal
      let pf ← try
          L.proveWith "pay" true 8 false (fun t w st s => L.Magnitude.runGaps t w st s {})
            goal facts a.isSome un
        catch _ => L.proveMeta goal {} facts a.isSome un
      -- These proofs share many subterms, and some linters visit every occurrence.
      mkAuxTheorem goal pf

end OAI.NumberTheory.EllipticRank.Inv.Palette
