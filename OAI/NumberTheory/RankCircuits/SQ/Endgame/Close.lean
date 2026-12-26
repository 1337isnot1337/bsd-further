/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Solo
public import OAI.NumberTheory.RankCircuits.SQ.Endgame.Ship

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]


namespace Tableau
variable {t : Tableau k I} {R : t.Flags}

/-- Every selection of references works. -/
theorem award (h : t.References R) :
    t.Award k t.m t.ε t.lam t.b t.τ t.X t.Y t.x t.y R where
  box i := (h i).box
  near i := h.near i
  single i := (h i).single
  pay routes δ L ideal echo F test close := by
    obtain ⟨s,-⟩ := h.study
    have a := Tests.joint h test ideal echo close
      _ (s.reward_bound ideal routes) (fun _ sharp => sharp.ship routes)
    have b : t.net F R + (routes.reward t.y L).val ≲[t.ε ^ 2]
        t.τ*t.ε ^ 2 + (1+100*δ)*t.H*t.V + 1000*t.J := by
      xtrop +cash only [a,echo.gap,δ*t.H*t.V]
    simp only [score_eq,h_eq,v_eq,j_eq,← Finset.sum_div]
    rw [← net,← add_div]
    xtrop +cash only [b]
end Tableau

/-- A valid board whose anchor pays has reference outcomes satisfying the award. -/
theorem Board.Valid.exists_award {Q : Board z I} {m : Scale} {ε lam b τ : ℝˢ} {a : Slot}
    {X Y : k.space.Flag} {xa ya : (z.X a).Flag} {x y : Q.Flags}
    (valid : Q.Valid k m ε lam b a X Y xa ya x y) (pay : AnchorPay k m ε lam τ a xa ya) :
    ∃ R, Q.Award k m ε lam b τ X Y x y R := by
  let t : Tableau k I := ⟨Q, m, ε, lam, b, τ, a, X, Y, xa, ya, x, y, valid, pay⟩
  obtain ⟨R, h⟩ := t.references
  exact ⟨R, Tableau.award h⟩

end OAI.NumberTheory.RankCircuits.SQ.Eng
