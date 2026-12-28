/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Might

import OAI.NumberTheory.RankCircuits.XL.Seed.Seedling
import OAI.NumberTheory.RankCircuits.XL.Seed.Fern
import OAI.NumberTheory.RankCircuits.XL.Seed.Treillage
public import OAI.NumberTheory.RankCircuits.XL.Classic.Bud
public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open Gal North

/-- Starting the lifting machine: approximate modularity of twisted octahedral lifts
from adequate mod 3 representations. -/
theorem octagon {p : Nat.Primes} (hp : p.val = 3) (r : GRes p) (adequate : r.Adequate) :
    ∃ (V : GRep p) (N : ℕ),
      V.bar = r ∧ 0 < N ∧ Classic.Bud p N V.trFr
        ∧ ∀ q ≠ p,
          V.FiniteAt q ∧ (r.Ur q → N.factorization q.val = 0)
            ∧ (r.Tame q → N.factorization q.val ≤ 2) :=
  Frond.octagon hp r adequate fun r ad =>
    have ⟨w⟩ := Facet.fern r ad
    ⟨w, w.realizes⟩
