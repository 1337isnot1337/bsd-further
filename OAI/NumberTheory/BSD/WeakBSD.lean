/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import Mathlib
import OAI.NumberTheory.BSD.RADCOM.Join.Part24
import OAI.NumberTheory.BSD.RADCOM.LowerShort
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Analytic
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model
import OAI.NumberTheory.RankCircuits.LT.Coda
import OAI.NumberTheory.RankCircuits.XL.Classic.Song
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Model
import OAI.NumberTheory.BSD.AtlasEuler

namespace OAI.NumberTheory.BSD

open RankCircuits.XL.Classic Transcendence.Modularity WeierstrassCurve
open scoped RADCOM

open IsLocalRing NumberField IsDedekindDomain Rat.HeightOneSpectrum in
/-- Transport the local polynomials at every prime before taking the Euler product. -/
private theorem atlas_tune
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (A : Atlas) (hp : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q)
    : ((↑) ∘ E.LFunction : ℕ → ℂ) = A.tune := by
  suffices E.LFunction = (⟨A.coeff, A.coeff_zero⟩ : ArithmeticFunction ℤ) by rw [this]; rfl
  rw [LFunction, A.coeff_euler (primesEquiv (R := 𝓞 ℚ))]
  apply congrArg
  ext1 v
  let q := primesEquiv v
  let i := (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let j := (adicCompletion.padicEquiv v).toRingEquiv
  have hc : Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = q.val :=
    (Nat.card_congr (ResidueField.mapEquiv i).toEquiv).trans
      ((Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _))
  have hE : (E.baseChange (v.adicCompletion ℚ)).map j.toRingHom = E.baseChange ℚ_[q] :=
    congrArg E.map
      (show j.toRingHom.comp (algebraMap ℚ _) = algebraMap ℚ ℚ_[q] from Subsingleton.elim ..)
  have : (E.baseChange (v.adicCompletion ℚ)).IsElliptic := by unfold baseChange; infer_instance
  have ht :=
    EC.localPair_transport (E.baseChange (v.adicCompletion ℚ)) i j
      (RingHom.ext (adicCompletionIntegers.coe_padicIntEquiv_apply v))
  rw [hE] at ht
  rw [localEulerFactor, localPowerSeries, EC.localPolynomial_eq, hc, ← ht, ← EC.localPolynomial_eq,
    hp]

open Polynomial in
private theorem eventually_trace
    {E : WeierstrassCurve ℚ} {W : RADCOM.Curve}
    (u : WeierstrassCurve.VariableChange ℚ) (heq : u • E = W.weier ℚ)
    {A : Atlas}
    (hA
      : ∀ p : Nat.Primes, (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val) = A.poly p)
    : ∀ᶠ p in Filter.cofinite, W.tr p = A.trace p := by
  have h : W.integral.Δ ≠ 0 := by
    rw [RADCOM.Curve.integral_delta]
    exact mul_ne_zero (by norm_num) W.disc
  filter_upwards [OAI.NumberTheory.RankCircuits.HW.eventually_lp h u heq] with p hp
  have hp' : A.poly p = 1 - C (W.tr p) * X + C (p.val : ℤ) * X ^ 2 := (hA p).symm.trans hp
  have := congrArg (fun r => r.coeff 1) hp'.symm
  simpa [Atlas.poly, coeff_X_pow] using this

/--
Apply the short-model lower bound at the actual order of vanishing, then
transport the rank across the change of variables.
-/
private theorem rank_lower
    (lower : RADCOM.LowerShort)
    (E : WeierstrassCurve ℚ) [hE : E.IsElliptic]
    (A : Atlas) (hp : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q)
    (a : ℕ) (est : ∀ tr, tr =ᶠ[Filter.cofinite] A.trace → RADCOM.PrimeEstimates tr a)
    : (a : Cardinal) ≤ RankCircuits.HW.pointRank E := by
  rcases Nat.eq_zero_or_pos a with rfl | pos
  · simp
  obtain ⟨W, ⟨h₁, h₂, h₃, hd⟩, c, hc⟩ := RankCircuits.HW.exists_short E
  have : W.IsShortNF := ⟨h₁, h₂, h₃⟩
  rw [Δ_of_isShortNF] at hd
  let C : RADCOM.Curve := ⟨W.a₄, W.a₆, right_ne_zero_of_mul hd⟩
  have h : W = C.integral := by ext <;> first | assumption | rfl
  replace hc : c • E = C.weier ℚ := by rw [hc, h]; rfl
  obtain ⟨P, hP⟩ := lower C a pos (est C.tr (eventually_trace c hc hp))
  rw [RankCircuits.HW.pointRank, ← (RankCircuits.HW.VC.equiv E c).toIntLinearEquiv.rank_eq, hc,
    ← (C.pointEquiv ℚ).toIntLinearEquiv.rank_eq]
  exact Module.le_rank_iff.mpr ⟨P, Fintype.linearIndependent_iff.mpr fun v hv => congrFun (hP v hv)⟩

end OAI.NumberTheory.BSD

@[expose] public section

namespace HasseWeil

variable {K : Type*} [Field K] [NumberField K]

/--
The $L$-series of `E` has the meromorphic continuation `L` if `L` is meromorphic on
$\mathbb{C}$ and agrees with `E.LSeries` on $\operatorname{Re} s > 3/2$, where the series
converges absolutely.
-/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

end HasseWeil

namespace WeierstrassCurve.Affine

open HasseWeil

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : Affine K)

/--
Weak BSD asserts that the L-series admits a meromorphic continuation
whose order at one equals the Mordell–Weil rank.
-/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

end NumberField

namespace Rat

variable (E : Affine ℚ) [E.IsElliptic]

open OAI.NumberTheory in
/-- The **weak Birch and Swinnerton-Dyer conjecture** over `ℚ`, a Clay Millennium Prize Problem. -/
theorem weakBSD : NumberField.WeakBSD E := by
  obtain ⟨A, hA, hp⟩ := RankCircuits.LT.modularity E inferInstance
  obtain ⟨L, hL, hseries, est⟩ := BSD.RADCOM.C09.Energy.Elliptic.continuation hA hp
  obtain ⟨a, ha, hr⟩ := BSD.RADCOM.Join.arithmetic E inferInstance L hL A hp
  refine ⟨L, ⟨fun z => (hL.1.analyticAt z).meromorphicAt, ?_⟩, ?_⟩
  · intro s hs
    rw [hseries s hs, WeierstrassCurve.LSeries, BSD.atlas_tune E A hp]
  · have h : Module.rank ℤ E.Point = (a : Cardinal) :=
      le_antisymm hr (BSD.rank_lower BSD.RADCOM.Join.LowerShort E A hp a (est a ha))
    rw [(hL.1.analyticAt 1).meromorphicOrderAt_eq, ha, ENat.map_natCast,
      Module.finrank_eq_of_rank_eq h]
    rfl

end Rat

end WeierstrassCurve.Affine
