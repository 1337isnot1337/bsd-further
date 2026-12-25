/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Geometry
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ledge
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Generic
public import OAI.NumberTheory.RankCircuits.XL.Classic.Signal
public import OAI.NumberTheory.RankCircuits.XL.Reef.Mast
public import OAI.NumberTheory.RankCircuits.XL.Reef.Cruise
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Sparks
public import OAI.NumberTheory.RankCircuits.XL.Sys.Bell

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Analytic Auto Gal Filter

private lemma puff (p : Nat.Primes) :
    ∀ᶠ q in cofinite, Tack.Puff p (Sect (V p)) q (Zq q) := by
  filter_upwards [eventually_cofinite_ne p] with q hq
  obtain ⟨b,h⟩ := Fiber.spec p q hq.symm
  exact ⟨b,Nat.cast_ne_zero.mpr h.pos.ne',fun x hx => by
    rw [Nat.cast_smul_eq_nsmul]; exact h.es x hx⟩

theorem signal_of_transcendental [Geometry] [Ledge] [Germs] [Sparks] [Sys.Bell]
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (P : Pt (spread E Xcyc)) (hP : Transcendental ℚ P.x)
    {p : Nat.Primes} (hp : 2 < p.val) (W : GRep p) (hr : Realizes E W) (hi : W.Irred) :
    Classic.Signal p W.trFr := by
  obtain ⟨c⟩ := Jet.cruise P hP
  obtain ⟨A, ha, _⟩ := Ledge.matchPoly E
  have he := ha p hp W hr
  obtain ⟨r⟩ := hr
  exact (c.braid r).signal hi (Sys.Bell.diagnostic W hp hi) he (puff p) scalar_V (Sparks.law p)
