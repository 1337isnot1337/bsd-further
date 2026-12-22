/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.Particle.Ledger
public import OAI.NumberTheory.EllipticRank.Particle.Basic
import OAI.NumberTheory.EllipticRank.Inv.Game.Sep
import Mathlib.Topology.Order.Lattice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open Finset
open scoped Classical

namespace Desk

variable {X : Type} {D : Desk X} {L : Ledger X}

open OAI.NumberTheory.RankCircuits.NSA

/-- On a compact set the largest coordinate is bounded below, so its bound can be subtracted. -/
private theorem orthant
    {I : Type} [Fintype I]
    (s : Set (I → ℝ))
    (ns : s.Nonempty) (cs : Convex ℝ s) (ks : IsCompact s) (h : ∀ f ∈ s, ¬ ∀ i, f i ≤ 0)
    : ∃ p : FProb I, ∀ f ∈ s, 0 < p.eval f := by
  have : Nonempty I := let ⟨f, hf⟩ := ns; (not_forall.mp (h f hf)).nonempty
  obtain ⟨g, hg, least⟩ := ks.exists_isMinOn ns (f := fun f => univ.sup' univ_nonempty f)
    (Continuous.finset_sup'_apply _ fun i _ => continuous_apply i).continuousOn
  obtain ⟨i, hi⟩ := not_forall.mp (h g hg)
  obtain ⟨p, nonneg, one, hp⟩ :=
    Inv.Palette.frequencies _ (cs.translate fun _ => -univ.sup' univ_nonempty g) <| by
      rintro _ ⟨f, hf, rfl⟩ lt
      exact (least hf).not_gt ((sup'_lt_iff _).mpr fun i _ => by simpa using lt i)
  refine ⟨⟨(FMeasure.count univ).density p fun i _ => nonneg i, by simpa using one⟩, fun f hf => ?_⟩
  have le : ∀ i, g i ≤ ∑ j, p j * f j := by
    simpa [mul_add, sum_add_distrib, ← sum_mul, one] using hp _ ⟨f, hf, rfl⟩
  simpa using (not_le.mp hi).trans_le (le i)

variable {I : Type}

theorem separate
    [Fintype I]
    (p : Point X →ₗ[ℝ] (I → ℝ)) (cp : Continuous p)
    {n} (v : D.Viable L n) (h : D.Ded L n (fun x => ¬ ∀ i, p x i ≤ 0))
    : ∃ P : FProb I, D.Ded L n (fun x => 0 < P.eval (p x)) := by
  obtain ⟨s, m, w, h⟩ := h
  obtain ⟨P, e⟩ :=
    orthant _ ((v.here m w).image p) ((D.convex_locus _).linear_image p)
      ((D.compact_locus _).image cp) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  exact ⟨P, s, m, w, fun _ hx => e _ ⟨_, hx, rfl⟩⟩
