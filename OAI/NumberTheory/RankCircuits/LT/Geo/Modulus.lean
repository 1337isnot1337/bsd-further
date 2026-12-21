/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo

/-
The extension from one variable in this file adapts Mathlib proofs,
modified here (notably for nonarchimedean fields).
Credits (LICENSE refers to the Mathlib LICENSE; Apache license text
also at repository root):

Mathlib.MeasureTheory.Measure.Lebesgue.Basic:
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Sébastien Gouëzel, Yury Kudryashov

Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar:
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Sébastien Gouëzel
-/

open MeasureTheory MeasureTheory.Measure Metric Filter Set Module
open scoped Pointwise ENNReal NNReal

/-- Haar normalization condition on ground-field norm (for ℝ and ℚ_p). -/
class JacGround (𝕜 : Type) [NontriviallyNormedField 𝕜] : Prop where
  map_det
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [MeasurableSpace E]
    [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E →ₗ[𝕜] E} (hf : LinearMap.det f ≠ 0)
    : Measure.map f μ = ENNReal.ofReal ‖(LinearMap.det f)⁻¹‖ • μ

instance : JacGround ℝ := ⟨by intros; apply map_linearMap_addHaar_eq_smul_addHaar; assumption⟩

section padic

variable
  {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]

private theorem ball_count : μ (closedBall 0 1) = p * μ (closedBall 0 (p : ℝ)⁻¹) := by
  have hh (x : ℚ_[p]) : ‖x‖ < 1 ↔ x ∈ closedBall 0 (p : ℝ)⁻¹ := by
    simpa using Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0
  let S (i : ℕ) := (· - (i : ℚ_[p])) ⁻¹' closedBall 0 (p : ℝ)⁻¹
  have hex (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ∃! i, i < p ∧ x ∈ S i := by
    simpa only [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
        ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, hh, S, mem_preimage, PadicInt.coe_sub,
        PadicInt.coe_natCast]
      using! PadicInt.existsUnique_mem_range ⟨x, h⟩
  have sub {x} {i : ℕ} (h : x ∈ S i) : ‖x‖ ≤ 1 := by
    simpa only [sub_add_cancel] using
      (Padic.nonarchimedean (x - (i : ℚ_[p])) (i : ℚ_[p])).trans
        (max_le ((hh _).mpr h).le
          (by simpa using (show ‖((i : ℤ_[p]) : ℚ_[p])‖ ≤ 1 from (i : ℤ_[p]).2)))
  have dj : Pairwise (Function.onFun Disjoint fun i : Fin p => S i) := fun i j h =>
    disjoint_left.mpr fun _ hi hj => h (Fin.ext ((hex _ (sub hi)).unique ⟨i.2, hi⟩ ⟨j.2, hj⟩))
  have union : closedBall (0 : ℚ_[p]) 1 = ⋃ i : Fin p, S i := by
    ext x
    rw [mem_closedBall_zero_iff, mem_iUnion]
    exact ⟨fun h => let ⟨i, hi, hs⟩ := (hex x h).exists; ⟨⟨i, hi⟩, hs⟩, fun ⟨_, h⟩ => sub h⟩
  rw [union, measure_iUnion dj fun _ => measurableSet_closedBall.preimage (by fun_prop),
    tsum_fintype]
  simp only [S, sub_eq_add_neg, measure_preimage_add_right]
  simp

include μ in
private theorem dist_char (x : ℚ_[p]ˣ) : distribHaarChar ℚ_[p] x = ‖(x : ℚ_[p])‖₊ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpos : μ (closedBall 0 1) ≠ 0 := (measure_closedBall_pos μ 0 zero_lt_one).ne'
  have hfin : μ (closedBall 0 1) ≠ ∞ := (isCompact_closedBall ..).measure_lt_top.ne
  let P : ℚ_[p]ˣ := Units.mk0 p (Nat.cast_ne_zero.mpr hp.ne')
  let n := Padic.valuation (x : ℚ_[p])
  have N : ‖(x : ℚ_[p])‖ = (p : ℝ)⁻¹ ^ n := by
    rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, zpow_neg, inv_zpow]
  have un (a b : ℚ_[p]ˣ) (h : ‖(a : ℚ_[p])‖ = ‖(b : ℚ_[p])‖)
      : distribHaarChar ℚ_[p] a = distribHaarChar ℚ_[p] b :=
    distribHaarChar_eq_of_measure_smul_eq_mul hpos hfin <| by
      rw [distribHaarChar_mul]
      change μ ((a : ℚ_[p]) • _) = μ ((b : ℚ_[p]) • _)
      rw [smul_closedBall' a.ne_zero, smul_closedBall' b.ne_zero, h, smul_zero, smul_zero]
  have hP : distribHaarChar ℚ_[p] P = (p : ℝ≥0)⁻¹ :=
    distribHaarChar_eq_of_measure_smul_eq_mul hpos hfin <| by
      change μ ((p : ℚ_[p]) • _) = _
      rw [smul_closedBall' (Nat.cast_ne_zero.mpr hp.ne'), smul_zero, Padic.norm_p, mul_one,
        ball_count, ENNReal.coe_inv (by positivity), ENNReal.coe_natCast,
        ENNReal.inv_mul_cancel_left (by positivity) (by simp)]
  rw [un x (P ^ n) (by rw [N, Units.val_zpow_eq_zpow_val, norm_zpow]; simp [P, Padic.norm_p]),
    map_zpow, hP]
  exact NNReal.eq (by simpa using N.symm)

open Matrix in
include μ in
private theorem map_matrix_pi
    {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ_[p]} (hM : det M ≠ 0)
    : Measure.map (toLin' M) (Measure.pi fun _ => μ)
      = ENNReal.ofReal ‖(det M)⁻¹‖ • Measure.pi fun _ => μ := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro D hD
    have hD' (i) : D i ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (by rwa [det_diagonal] at hD) i (Finset.mem_univ i)
    have hdiag
        : ENNReal.ofReal ‖det (diagonal D)‖
            • Measure.map (toLin' (diagonal D)) (Measure.pi fun _ => μ)
          = Measure.pi fun _ => μ := by
      refine (Measure.pi_eq fun s hs => ?_).symm
      rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.map_apply (LinearMap.continuous_on_pi _).measurable (.univ_pi hs)]
      have hpre
          : toLin' (diagonal D) ⁻¹' univ.pi s
            = univ.pi fun i => (Units.mk0 (D i) (hD' i))⁻¹ • s i := by
        ext x
        simp [diagonal_toLin', Units.smul_def, mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero (hD' _))]
      rw [hpre, Measure.pi_pi, det_diagonal, norm_prod,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => norm_nonneg _, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← distribHaarChar_mul μ, dist_char μ, ← mul_assoc, ← ENNReal.ofReal_coe_nnreal,
        coe_nnnorm, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul]
      simp [hD' i]
    conv_rhs => rw [← hdiag]
    rw [smul_smul, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, inv_mul_cancel₀ hD, norm_one,
      ENNReal.ofReal_one, one_smul]
  · intro t
    simp_rw [Matrix.TransvectionStruct.det, _root_.inv_one, norm_one, ENNReal.ofReal_one, one_smul]
    have ht : Measurable (toLin' t.toMatrix) := (LinearMap.continuous_on_pi _).measurable
    refine (Measure.pi_eq (μ := fun _ => μ) fun s hs => ?_).symm
    have h2s : MeasurableSet (univ.pi s) := .univ_pi hs
    simp_rw [← Measure.pi_pi, ← lintegral_indicator_one h2s]
    rw [lintegral_map (measurable_one.indicator h2s) ht]
    refine lintegral_eq_of_lmarginal_eq {t.i} ((measurable_one.indicator h2s).comp ht)
      (measurable_one.indicator h2s) ?_
    simp_rw [lmarginal_singleton]
    ext x
    cases t with
    | mk ti tj hij c =>
      simp [transvection, single_mulVec, hij.symm, ← Function.update_add,
        lintegral_add_right_eq_self fun xi => indicator (univ.pi s) 1 (Function.update x ti xi)]
  · intro A B _ _ IHA IHB
    have hc (X : Matrix ι ι ℚ_[p]) : Measurable (toLin' X) :=
      (LinearMap.continuous_on_pi _).measurable
    rw [toLin'_mul, det_mul, LinearMap.coe_comp, ← Measure.map_map (hc A) (hc B), IHB,
      Measure.map_smul _ (hc A).aemeasurable, IHA, smul_smul, ← ENNReal.ofReal_mul (norm_nonneg _),
      ← norm_mul, mul_comm, mul_inv]

include μ in
private theorem map_linearMap_pi
    {ι : Type} [Finite ι]
    {f : (ι → ℚ_[p]) →ₗ[ℚ_[p]] ι → ℚ_[p]} (hf : LinearMap.det f ≠ 0)
    (ν : Measure (ι → ℚ_[p])) [IsAddHaarMeasure ν]
    : Measure.map f ν = ENNReal.ofReal ‖(LinearMap.det f)⁻¹‖ • ν := by
  classical
  cases nonempty_fintype ι
  rw [isAddLeftInvariant_eq_smul ν (Measure.pi fun _ => μ),
    Measure.map_smul _ f.continuous_on_pi.measurable.aemeasurable, smul_comm]
  congr 1
  simpa only [LinearMap.det_toMatrix', Matrix.toLin'_toMatrix'] using
    map_matrix_pi μ (M := LinearMap.toMatrix' f) (by rwa [LinearMap.det_toMatrix'])

end padic

instance (p : ℕ) [Fact p.Prime] : JacGround ℚ_[p] where
  map_det {E} _ _ _ _ _ μ _ {f} hf := by
    borelize ℚ_[p]
    let μ₀ : Measure ℚ_[p] := addHaar
    let e : E ≃L[ℚ_[p]] (Fin (finrank ℚ_[p] E) → ℚ_[p]) :=
      (Module.finBasis ℚ_[p] E).equivFun.toContinuousLinearEquiv
    let g := e.toLinearMap.comp (f.comp e.symm.toLinearMap)
    have gdet : LinearMap.det g = LinearMap.det f := LinearMap.det_conj f e.toLinearEquiv
    have he := e.continuous.measurable
    have hes := e.symm.continuous.measurable
    have hg := g.continuous_of_finiteDimensional.measurable
    have hfg : (f : E → _) = e.symm ∘ g ∘ e := by ext x; simp [g]
    have : IsAddHaarMeasure (map e μ) :=
      e.toLinearEquiv.toAddEquiv.isAddHaarMeasure_map μ e.continuous e.symm.continuous
    rw [hfg, ← map_map hes (hg.comp he), ← map_map hg he, map_linearMap_pi μ₀ (gdet ▸ hf) (map e μ),
      gdet, Measure.map_smul _ hes.aemeasurable, map_map hes he,
      show e.symm ∘ e = id from funext e.symm_apply_apply, Measure.map_id]

theorem JacGround.image_det
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [JacGround 𝕜]
    {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [MeasurableSpace E]
    [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E →ₗ[𝕜] E} (hf : LinearMap.det f ≠ 0)
    (s : Set E)
    : μ (f '' s) = ENNReal.ofReal ‖LinearMap.det f‖ * μ s := by
  have h : MeasurableEmbedding f :=
    (f.equivOfDetNeZero hf).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  conv_rhs =>
    rhs
    rw [← preimage_image_eq s h.injective, ← h.map_apply, JacGround.map_det μ hf,
      Measure.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul, mul_inv_cancel₀ hf, norm_one,
    ENNReal.ofReal_one, one_mul]

end OAI.NumberTheory.RankCircuits.LT.Geo
