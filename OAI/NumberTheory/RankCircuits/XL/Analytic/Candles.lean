/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Globe

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open UpperHalfPlane FieldChart
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped LaurentSeries Manifold

/-- Fixed under q-coefficient Galois action over K. -/
def OverField {p : Primes} (K : Subfield ℂ) (w : V p) : Prop :=
  ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → Duo.diag cyclHat (resC σ) • w = w

/-- Analytic nth root, with its series. -/
structure GlowRoot (N : ℕ) [NeZero N] (n : ℕ) (x : X) (s : ℂ⸨X⸩) (F : ℍ → ℂ) : Prop where
  holo : MDiff F
  root : F ^ n = face x
  reads : Reads N x (s ^ n)
  sum (τ : ℍ) : s.HasSumAt (q N τ) (F τ)
  skew (γ : SG) (hγ : γ ∈ CongruenceSubgroup.Gamma N) (h : γ 0 1 = 0) (τ : ℍ) : F (γ • τ) = F τ

end OAI.NumberTheory.RankCircuits.XL.Analytic
