/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Adj
public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p : Nat.Primes}

/-- Continuous cocycle, unramified outside S∪Q, with trivializations on S. -/
def GRes.Framed (r : GRes p) (S Q : Finset Nat.Primes) (c : GQ → sl p) (b : {q // q ∈ S} → sl p)
    : Prop :=
  r.IsCocycle c ∧ (∀ q ∉ S ∪ Q, ∀ g ∈ inertia q, c (loc q g) = 0)
    ∧ ∀ q : S, ∀ g : GLoc q.val, c (loc q.val g) = r.adj (loc q.val g) (b q) - b q

end OAI.NumberTheory.RankCircuits.XL.Gal
