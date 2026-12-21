/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Mass
public import OAI.NumberTheory.RankCircuits.Arithmetic
public import OAI.NumberTheory.RankCircuits.EC.Cos
public import OAI.NumberTheory.RankCircuits.Window.End.Large
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Model
public import OAI.NumberTheory.BSD.RADCOM.ST.Trace
import OAI.NumberTheory.RankCircuits.EC.Existence
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Nonvanishing

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window Filter

/--
Runs cell tests for each environment, on some cofinite set avoiding
an arbitrary finite initial segment or exceptions.
-/
def Tests : Prop :=
  ∀ e : EC.Env, ∀ T : Set Nat.Primes, Tᶜ.Finite → ∃ S ⊆ T, Sᶜ.Finite ∧ CellTests S e.θ e.r

open BSD.RADCOM

/-- If the rank exceeded the analytic order, a family of `a + 1` independent
points would give a radial score larger than the elliptic ramp allows. -/
theorem arithmetic_of_window
    (rh : Zeta.RH ℚ) (hw : Tests) : Arithmetic := by
  refine ⟨rh, ?_⟩
  intro W a B G m neg htr ramps
  by_contra! tooLarge
  have rank : ((a + 1 : ℕ) : Cardinal) ≤ Module.rank ℤ (W.weier ℚ).toAffine.Point := by
    simpa [Cardinal.succ_natCast] using Order.succ_le_of_lt tooLarge
  obtain ⟨P, hP⟩ := Module.le_rank_iff.mp rank
  obtain ⟨e, ha, hb, size⟩ := EC.exists_env_of_independent W.disc (Nat.succ_pos a) P hP
  have trace_eq : e.tr = W.tr := by
    rw [EC.Model.tr, ha, hb]
    rfl

  -- Compare the cell tests with the ramp on a common cofinite set of primes.
  obtain ⟨S, hsub, hS, tests⟩ := hw e (B.good ∩ {p | p ∉ e.bad})
    (inter_mem (Filter.mem_cofinite.mpr B.cofinite)
      (Filter.mem_cofinite.mpr (e.bad.finite_toSet.subset fun _ h => not_not.mp h)))
  have angle (p) (hp : p ∈ S) :
      2 * Real.sqrt p.val * Real.cos (e.θ p) = (W.tr p : ℝ) := by
    rw [← trace_eq]
    exact (e.clean_good p (hsub hp).2).hasse_cos
  have trace : m.R.Trace e.tr := trace_eq.symm ▸ htr
  -- The scalar estimate controls the window on all good primes and on S.
  -- The elliptic estimate on S then identifies the leading term of the score.
  have hz := (kernelFacts (ramps.scalar B.good B.cofinite)).bound_Z
  obtain ⟨mixed, approx⟩ := m.trace_control neg trace hz (hsub.trans Set.inter_subset_left) hS
  have radial := tests.radial hS (fun p hp => ⟨(e.clean_good p (hsub hp).2).1,
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, _, angle p hp⟩)
    (kernelFacts (ramps.scalar S hS)) mixed approx
  have bound := score_le_of_ramps S angle (ramps.elliptic S hS) radial
  exact Nat.not_succ_le_self a (size.symm.trans_le bound)

end OAI.NumberTheory.RankCircuits.HW
