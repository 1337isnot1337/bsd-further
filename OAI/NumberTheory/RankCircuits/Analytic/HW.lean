/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Mass
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Model
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Continue
public import OAI.NumberTheory.RankCircuits.Window.End.Large
public import OAI.NumberTheory.RankCircuits.XL.Modularity
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.EulerLog

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window Filter

/-- Runs cell tests for each environment, on some cofinite set avoiding
an arbitrary finite initial segment or exceptions. -/
def Tests : Prop :=
  ∀ e : EC.Env, ∀ r : ℕ, (r = 0 ∨ r = e.r ∧ e.Untwisted) →
    ∀ T : Set Nat.Primes, Tᶜ.Finite →
      ∃ S ⊆ T, Sᶜ.Finite ∧ CellTests S e.θ e.flip r

private lemma traceAngle (e : EC.Env) (p : Nat.Primes) (hp : 4 < p.val)
    (a : ℤ) (ha : 2 * Real.sqrt p.val * Real.cos (e.angle p) = a) :
    TraceAngle p (e.θ p) := by
  refine ⟨hp, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  unfold EC.Base.angle at ha
  split at ha
  · rw [Real.cos_add_pi, mul_neg] at ha
    exact ⟨-a, by push_cast; rw [← ha, neg_neg]⟩
  · exact ⟨a,ha⟩

open OAI.NumberTheory.BSD.RADCOM.C09.Energy (pairTrace)
open XL.Classic

open Polynomial in
private lemma env_trace (hec : EC.Existence) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    {A : Atlas} (hp : ∀ p, lp E p = A.poly p)
    (r : ℕ) (hr : (r : Cardinal) ≤ pointRank E) :
    ∃ e : EC.Env, (r = 0 ∨ (r = e.r ∧ e.Untwisted)) ∧
      ∀ᶠ p in cofinite, 2 * Real.sqrt p.val * Real.cos (e.angle p) = (A.trace p : ℝ) := by
  obtain ⟨W,hW,c,hc⟩ := exists_short E
  have hle : (r : Cardinal) ≤ pointRank (W.map (Int.castRingHom ℚ)) := by
    rwa [← hc, pointRank, (VC.equiv E c).toIntLinearEquiv.rank_eq]
  obtain ⟨P,hP⟩ := Module.le_rank_iff.mp hle
  obtain ⟨e,he⟩ := hec W hW r P hP
  refine ⟨e,he.rank_or,?_⟩
  have hcof : ∀ᶠ p in cofinite, p ∉ e.bad :=
    e.bad.finite_toSet.subset (fun _ h => not_not.mp h)
  filter_upwards [eventually_lp hW.2.2.2 c hc, hcof] with p h h'
  rw [he.cos p h']
  have eq := congrArg (fun P : ℤ[X] => P.coeff 1) (h.symm.trans (hp p))
  exact_mod_cast (show EC.curveTrace W p = A.trace p by simpa [Atlas.poly, coeff_X_pow] using eq)

private lemma match_powers {a : Nat.Primes → ℤ} {θ : Nat.Primes → ℝ} (i : PPIdx)
    (h : 2 * Real.sqrt i.1.val * Real.cos (θ i.1) = (a i.1 : ℝ)) :
    pairTrace a i.1 (ppow i) = 2 * Real.cos (ppAngle θ i) := by
  have pos : 0 < (i.1.val:ℝ) := by exact_mod_cast i.1.prop.pos
  have ht : (a i.1 : ℝ) / Real.sqrt i.1.val = 2 * Real.cos (θ i.1) := by
    rw [div_eq_iff (by positivity), ← h]
    ring
  unfold pairTrace ppAngle
  rw [ht]
  by_cases hi : i.2 <;> simp [ppow,hi,Real.cos_two_mul]
  ring

theorem arithmetic_of_window
    (haar : Echo.HaarTraces) (modularity : XL.Modularity) (rh : Zeta.RH ℚ) (hec : EC.Existence) (hw : Tests) :
    Arithmetic := by
  intro E hE
  obtain ⟨A,ha,hp⟩ := modularity E hE
  obtain ⟨L,hL,_⟩ := ha.continuation E hp
  obtain ⟨T,agree,hlog⟩ := BSD.RADCOM.C09.Energy.Elliptic.logarithm hp hL.2 EventuallyEq.rfl
  suffices h : Radial E from ⟨h.rankBound,h.ellipticRH,h⟩
  intro r hr
  obtain ⟨e,he,h⟩ := env_trace hec E hp r hr
  let U := {p | (∀ j : ℕ+, j.val ≤ 2 → T.a (p,j) = pairTrace A.trace p j.val) ∧
    2 * Real.sqrt p.val * Real.cos (e.angle p) = (A.trace p : ℝ) ∧ TraceAngle p (e.θ p)}
  have hU : U ∈ cofinite := by
    filter_upwards [agree, h, eventually_large 4] with p ht hp h4
    exact ⟨ht,hp,traceAngle e p h4 _ hp⟩
  obtain ⟨S,hs,hS,ht⟩ := hw e r he U hU
  have hpair : Echo.Pairs S e.θ := Echo.pairs haar ⟨e.a, e.b, e.disc⟩ hS
  have hk : RadialScores S e.angle r :=
    ht.radial hpair (fun p hp => (hs hp).2.2) (kernelFacts rh hS)
  refine continued_scores hL hlog hS hk fun i hi => ?_
  exact ((hs hi).1 (inc i).2 (inc_small i)).trans
    (match_powers (a := A.trace) (θ := e.angle) i (hs hi).2.1)

end OAI.NumberTheory.RankCircuits.HW
