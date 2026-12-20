/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Mass
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Model
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Continue
public import OAI.NumberTheory.RankCircuits.Window.End.Large
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.EulerLog

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window Filter

/-- Runs cell tests for each environment, on some cofinite set avoiding
an arbitrary finite initial segment or exceptions. -/
def Tests : Prop :=
  ∀ e : EC.Env, ∀ T : Set Nat.Primes, Tᶜ.Finite →
    ∃ S ⊆ T, Sᶜ.Finite ∧ CellTests S e.θ e.r

open OAI.NumberTheory.BSD.RADCOM.C09.Energy (pairTrace)
open XL.Classic

open Polynomial in
private lemma env_trace (hec : EC.Existence) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {A : Atlas} (hp : ∀ p, lp E p = A.poly p)
    (r : ℕ) (hr0 : 0 < r) (hr : (r : Cardinal) ≤ pointRank E) :
    ∃ e : EC.Env, r = e.r ∧
      ∀ᶠ p in cofinite, 2 * Real.sqrt p.val * Real.cos (e.θ p) = (A.trace p : ℝ) := by
  obtain ⟨W,hW,c,hc⟩ := exists_short E
  have hle : (r : Cardinal) ≤ pointRank (W.map (Int.castRingHom ℚ)) := by
    rwa [← hc, pointRank, (VC.equiv E c).toIntLinearEquiv.rank_eq]
  obtain ⟨P,hP⟩ := Module.le_rank_iff.mp hle
  obtain ⟨e,he⟩ := hec W hW r hr0 P hP
  refine ⟨e,he.rank,?_⟩
  have hcof : ∀ᶠ p in cofinite, p ∉ e.bad :=
    e.bad.finite_toSet.subset (fun _ h => not_not.mp h)
  filter_upwards [eventually_lp hW.2.2.2 c hc, hcof] with p h h'
  rw [he.cos p h']
  have eq := congrArg (fun P : ℤ[X] => P.coeff 1) (h.symm.trans (hp p))
  exact_mod_cast (show EC.curveTrace W p = A.trace p by simpa [Atlas.poly, coeff_X_pow] using eq)

theorem arithmetic_of_window
    (haar : Echo.HaarTraces) (rh : Zeta.RH ℚ) (hec : EC.Existence) (hw : Tests) :
    Arithmetic := by
  intro E hE L hL A hp
  obtain ⟨T,agree,hlog⟩ := BSD.RADCOM.C09.Energy.Elliptic.logarithm (A := A) hp hL.2 EventuallyEq.rfl
  apply bounds_of_estimates hL (hlog 1 (by norm_num)).1
  intro r hr0 hr
  obtain ⟨e,rfl,h⟩ := env_trace hec E (A := A) hp r hr0 hr
  let U := {p | (∀ j : ℕ+, j.val ≤ 2 → T.a (p,j) = pairTrace A.trace p j.val) ∧
    2 * Real.sqrt p.val * Real.cos (e.θ p) = (A.trace p : ℝ) ∧ TraceAngle p (e.θ p)}
  have hU : U ∈ cofinite := by
    filter_upwards [agree, h, eventually_large 4] with p ht hp h4
    exact ⟨ht,hp,⟨h4,⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,_,hp⟩⟩
  obtain ⟨S,hs,hS,ht⟩ := hw e U hU
  have hpair : Echo.Pairs S e.θ := Echo.pairs haar ⟨e.a, e.b, e.disc⟩ hS
  have hk := ht.radial hpair (fun p hp => (hs hp).2.2) (kernelFacts rh hS)
  refine continued_scores hL hlog hS hk fun i hi => ?_
  exact ((hs hi).1 (inc i).2 (inc_small i)).trans
    (match_powers (a := A.trace) (θ := e.θ) i (hs hi).2.1)

end OAI.NumberTheory.RankCircuits.HW
