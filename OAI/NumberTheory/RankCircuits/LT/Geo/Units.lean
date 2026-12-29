/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Vector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ENNReal

variable
  {G : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

private theorem haar_adjust
    [LocallyCompactSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (j : G → ℝ) (hp : ∀ x, 0 < j x) (hc : Continuous j) (hm : ∀ x y, j (x * y) = j x * j y)
    (hl : ∀ x s, μ ((x * ·) '' s) = ENNReal.ofReal (j x) * μ s)
    : ∃ ν : Measure G, ν.IsHaarMeasure ∧ Tide μ ν (.refl G) (fun x => (j x)⁻¹) := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (j x)⁻¹
  have ci : Continuous fun x => (j x)⁻¹ := hc.inv₀ (fun x => (hp x).ne')
  have : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal ci
  have ac : μ ≪ ν := withDensity_absolutelyContinuous' ci.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hp x))).ne')
  refine ⟨ν, ?_, ⟨fun _ _ => inv_pos.mpr (hp _), ci.continuousOn, ?_⟩⟩
  · refine { toIsFiniteMeasureOnCompacts := inferInstance,
             open_pos := fun U hU ne hz => (hU.measure_pos μ ne).ne' (ac hz),
             map_mul_left_eq_self := ?_ }
    intro x
    ext s hs
    let e := Homeomorph.mulLeft x
    have t := tide_homeo μ μ e (hp x) (hl x)
    have pre := hs.preimage e.continuous.measurable
    -- Left translation multiplies volume by j x and the density by its inverse.
    have change := t.lint pre (subset_univ _)
      (ENNReal.continuous_ofReal.comp ci).continuousOn
    change (∫⁻ y in e '' (e ⁻¹' s), ENNReal.ofReal (j y)⁻¹ ∂μ) = _ at change
    rw [image_preimage_eq _ e.surjective] at change
    change ν.map e s = ν s
    unfold ν
    rw [Measure.map_apply e.continuous.measurable hs, withDensity_apply _ pre,
      withDensity_apply _ hs, change]
    refine setLIntegral_congr_fun pre fun y _ => ?_
    change _ = ENNReal.ofReal (j x) * ENNReal.ofReal (j (x * y))⁻¹
    rw [← ENNReal.ofReal_mul (hp x).le, hm, mul_inv, mul_inv_cancel_left₀ (hp x).ne']
  · intro s hs _
    change ν (id '' s) = _
    rw [image_id]
    exact withDensity_apply _ hs

variable
  {K M : Type} [NontriviallyNormedField K] [ProperSpace K] [NormedRing M] [NormedAlgebra K M]
  [FiniteDimensional K M] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Jacobian calculation at the identity in an open unit group. -/
theorem pulse_units
    [JacGround K] [VectorJac K]
    (ν : Measure G) [ν.IsHaarMeasure]
    (u : G →* M) (hu : IsOpenEmbedding u)
    (f : G → G) (hf : f 1 = 1)
    (F : M → M) (hm : ∀ᶠ g in 𝓝 (1 : G), F (u g) = u (f g))
    (L : M →L[K] M)
    (ha : AnalyticAt K F 1) (hd : HasFDerivAt F L 1) (hn : L.det ≠ 0)
    : Pulse ν ν f 1 ‖L.det‖ := by
  borelize M
  have : ProperSpace M := FiniteDimensional.proper K M
  let vol : Measure M := addHaar
  let μ := Measure.comap u vol
  have μeq (s) : μ s = vol (u '' s) := hu.measurableEmbedding.comap_apply ..
  have : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' vol hu.continuous hu.measurableEmbedding
  have : μ.IsOpenPosMeasure := by
    constructor
    intro s hs ne
    rw [μeq]
    exact ((hu.isOpenMap s hs).measure_pos vol (ne.image _)).ne'
  let m := (Algebra.lmul K M).toMonoidHom.comp u
  let j (x : G) := ‖LinearMap.det (m x)‖
  have jm x y : j (x * y) = j x * j y := by
    unfold j
    rw [map_mul, map_mul, norm_mul]
  have jp x : 0 < j x :=
    norm_pos_iff.mpr (((Group.isUnit x).map m).map LinearMap.det).ne_zero
  have jc : Continuous j :=
    (ContinuousLinearMap.continuous_det.comp ((ContinuousLinearMap.mul K M).continuous.comp
      hu.continuous)).norm
  have hl (x) (s) : μ ((x * ·) '' s) = ENNReal.ofReal (j x) * μ s := by
    rw [μeq, μeq]
    have e : u '' ((x * ·) '' s) = (m x) '' (u '' s) := by
      rw [← image_comp, ← image_comp]
      exact EqOn.image_eq fun _ _ => map_mul u _ _
    rw [e]
    exact JacGround.image_det vol (norm_pos_iff.mp (jp x)) _
  obtain ⟨η, hη, ti⟩ := haar_adjust μ j jp jc jm hl
  let d := hu.toOpenPartialHomeomorph u
  have td : Tide μ vol d (fun _ => 1) :=
    ⟨fun _ _ => zero_lt_one, continuousOn_const, fun {s} _ _ => (μeq s).symm.trans (by simp)⟩
  rw [isMulLeftInvariant_eq_smul ν η]
  apply Pulse.smul
  refine (ti.symm.trans td).pullback (f := f) (F := F)
    (fun _ => ⟨trivial, trivial⟩) (by rw [hf]) hm ?_
  change Pulse vol vol F (u 1) _
  rw [map_one]
  exact VectorJac.pulse vol ha hd hn

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem Pulse.untranslate
    {ν : Measure G} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {f : G → G} {x r}
    (a b : G) (h : Pulse ν ν (fun g => a * f (g * x) * b) 1 r)
    : Pulse ν ν f x r := by
  have translate (e : G ≃ₜ G) (he : ν.map e = ν) (z : G) : Pulse ν ν e z 1 :=
    ⟨_, _, tide_of_map e he, trivial, rfl, fun _ _ => rfl⟩
  have pl (y z : G) : Pulse ν ν (y * ·) z 1 :=
    translate (Homeomorph.mulLeft y) (map_mul_left_eq_self ν y) z
  have pr (y z : G) : Pulse ν ν (· * y) z 1 :=
    translate (Homeomorph.mulRight y) (map_mul_right_eq_self ν y) z
  rw [← mul_inv_cancel x] at h
  simpa [Function.comp_def] using ((((pr x⁻¹ x).trans h).trans (pr b⁻¹ _)).trans (pl a⁻¹ _))

end OAI.NumberTheory.RankCircuits.LT.Geo
