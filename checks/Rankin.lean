module
import OAI.NumberTheory.RankCircuits.LT.Outer.Center
import OAI.NumberTheory.BSD.RADCOM.ST.Rankin.Atlas
import OAI.NumberTheory.BSD.RADCOM.ST.Rankin.Euler

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.BSD.RADCOM Filter
open XL.Seed LT.Outer XL.Classic

example (o : Oct) [Scout] {t : Nat.Primes → ℂ} {S : Set Nat.Primes}
    (cof : S ∈ cofinite) (band : Band t S)
    (ev : ∀ᶠ q in cofinite, o.Reply (fr q) 1 (t q)) : False := by
  apply o.center cof band
  exact ev

example (A : Atlas) (h : A.Strong) (a : Nat.Primes → ℤ)
    (he : ∀ᶠ p in cofinite, a p = A.trace p) : RankinBound a :=
  ST.Rankin.rankinBound_of_atlas A h a he

#print axioms OAI.NumberTheory.RankCircuits.LT.Outer.Oct.center
#print axioms OAI.NumberTheory.BSD.RADCOM.ST.Rankin.no_excess
#print axioms OAI.NumberTheory.BSD.RADCOM.ST.Rankin.rankinBound_of_atlas
