/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Eng.Routes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng

open Growth NSA Tally HX HX.Obj Square Square.Curve

variable {z : Station} {I : Type}

namespace Board

/-- Reference outcomes for a game. -/
structure Award [Fintype I] (Q : Board z I) (k : Setup z)
    (m : Scale) (ε lam b τ : ℝˢ) (X Y : k.space.Flag) (x y R : Q.Flags) : Prop where
  box (i) : (R i).box (10 * m.v)
  near (i) : ((R i).nd (y i)).val ≺ ε
  /-- Solo test. -/
  single (i : I) (T : (z.X (Q.s i)).Flag) (nudge : T.Nudged (R i) (Q.d i / 3)) :
    Q.score k ε lam i (x i) (R i) T ≤ₐ[2] τ + 1000 * Q.blemish k ε i
  /-- Joint test. -/
  pay {E} [Fintype E] (routes : Q.Routes k E) (δ : ℝˢ) (L : Q.Flags)
      (ideal : Q.Ideal ε y L) (echo : Q.Echo k m ε lam b δ X Y y L)
      (T : Q.Flags) (nudge : ∀ i, (T i).Nudged (R i) (Q.d i / 3))
      (close : ∀ i, ((T i).nd (L i)).val ≺ ε) :
    (∑ i, Q.score k ε lam i (x i) (R i) (T i)) + (routes.reward y L).val / ε ^ 2
      ≤ₐ[2] τ + (1 + 100*δ) * Q.h ε * Q.v ε + 1000 * Q.j k ε

end Board

end OAI.NumberTheory.RankCircuits.SQ.Eng
