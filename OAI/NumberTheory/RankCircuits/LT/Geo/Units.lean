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
    (μ : Measure G) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (j : G → ℝ) (hp : ∀ x, 0 < j x) (hc : Continuous j) (hm : ∀ x y, j (x * y) = j x * j y)
    (hl : ∀ x s, μ ((x * ·) '' s) = ENNReal.ofReal (j x) * μ s)
    : ∃ ν : Measure G, ν.IsHaarMeasure ∧ Tide μ ν (.refl G) (fun x => (j x)⁻¹) := by
  let ν := μ.withDensity fun x => ENNReal.ofReal (j x)⁻¹
  have ci : Continuous fun x => (j x)⁻¹ := hc.inv₀ (fun x => (hp x).ne')
  have t : Tide μ ν (.refl G) (fun x => (j x)⁻¹) := by
    refine ⟨fun _ _ => inv_pos.mpr (hp _), ci.continuousOn, ?_⟩
    intro s hs _
    change ν (id '' s) = _
    rw [image_id]
    exact withDensity_apply _ hs
  have : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal ci
  have ac : μ ≪ ν := withDensity_absolutelyContinuous' ci.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun x => (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hp x))).ne')
  have li (x : G) (s) (hs : MeasurableSet s) : ν ((x * ·) '' s) = ν s := by
    have e :=
      (t.symm.trans ((tide_homeo μ μ (Homeomorph.mulLeft x) (hp x) (hl x)).trans t)).image hs
        (fun _ _ => ⟨trivial, trivial, trivial⟩)
    have one (y) : ((j y)⁻¹)⁻¹ * (j x * (j (x * y))⁻¹) = 1 := by
      rw [hm, inv_inv, ← mul_assoc, mul_comm (j y)]
      exact mul_inv_cancel₀ (mul_ne_zero (hp x).ne' (hp y).ne')
    exact e.trans ((show _ = ∫⁻ _ in s, 1 ∂ν from
      setLIntegral_congr_fun hs (fun y _ =>
        (congrArg ENNReal.ofReal (one y)).trans ENNReal.ofReal_one)).trans (setLIntegral_one ..))
  refine ⟨ν, {
    toIsFiniteMeasureOnCompacts := inferInstance
    open_pos := fun U hU ne hz => hU.measure_ne_zero μ ne (ac hz)
    map_mul_left_eq_self := ?_
  }, t⟩
  intro x
  ext s hs
  have mx : Measurable (x * ·) := by fun_prop
  rw [Measure.map_apply mx hs, ← li x _ (hs.preimage mx),
    image_preimage_eq _ (Group.mulLeft_bijective x).surjective]

variable
  {K M : Type} [NontriviallyNormedField K] [ProperSpace K] [NormedRing M] [NormedAlgebra K M]
  [FiniteDimensional K M] [LocallyCompactSpace G] [SecondCountableTopology G]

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
  have : μ.IsOpenPosMeasure := IsOpenPosMeasure.comap vol hu
  -- The Jacobian is the norm of the determinant character of left multiplication.
  let m := (Algebra.lmul K M).toMonoidHom.comp u
  let χ : G →* K := LinearMap.det.comp m
  let j (x : G) := ‖χ x‖
  have jm x y : j (x * y) = j x * j y := by simp only [j, map_mul, norm_mul]
  have j1 : j 1 = 1 := by simp [j]
  have jp x : 0 < j x := norm_pos_iff.mpr ((Group.isUnit x).map χ).ne_zero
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
  have p : Pulse η vol d 1 1 :=
    ⟨_, _, ti.symm.trans td, ⟨trivial, trivial⟩, by simp [j1], fun _ _ => rfl⟩
  have q : Pulse vol η d.symm (F (d 1)) 1 := by
    have h1 : F (d 1) = d 1 := hm.self_of_nhds.trans (congrArg _ hf)
    rw [h1]
    exact ⟨
      _,
      _,
      td.symm.trans ti,
      ⟨d.map_source trivial, trivial⟩,
      by simp [d.left_inv (show 1 ∈ d.source from trivial), j1],
      fun _ _ => rfl
    ⟩
  have mid : Pulse vol vol F (d 1) ‖L.det‖ :=
    (show d 1 = 1 from map_one u).symm ▸ (VectorJac.pulse vol ha hd hn)
  have result := (p.trans mid).trans q
  rw [one_mul, mul_one] at result
  have endp : Pulse η η f 1 ‖L.det‖ := by
    apply result.congr
    filter_upwards [hm] with g hg
    exact (d.left_inv (show f g ∈ d.source from trivial)).symm.trans (congrArg d.symm hg.symm)
  rw [isMulLeftInvariant_eq_smul ν η]
  exact endp.smul _

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem Pulse.untranslate
    {ν : Measure G} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {f : G → G} {x r}
    (a b : G) (h : Pulse ν ν (fun g => a * f (g * x) * b) 1 r)
    : Pulse ν ν f x r := by
  have pl (y z : G) : Pulse ν ν (y * ·) z 1 := by
    apply pulse_homeo ν ν (Homeomorph.mulLeft y) zero_lt_one _ z
    intro s
    change ν ((y * ·) '' s) = _
    rw [← measure_preimage_mul ν y (_ '' s), preimage_image_eq _ (mul_right_injective y),
      ENNReal.ofReal_one, one_mul]
  have pr (y z : G) : Pulse ν ν (· * y) z 1 := by
    apply pulse_homeo ν ν (Homeomorph.mulRight y) zero_lt_one _ z
    intro s
    change ν ((· * y) '' s) = _
    rw [← measure_preimage_mul_right ν y (_ '' s), preimage_image_eq _ (mul_left_injective y),
      ENNReal.ofReal_one, one_mul]
  rw [← mul_inv_cancel x] at h
  simpa [Function.comp_def] using ((((pr x⁻¹ x).trans h).trans (pr b⁻¹ _)).trans (pl a⁻¹ _))

end OAI.NumberTheory.RankCircuits.LT.Geo
