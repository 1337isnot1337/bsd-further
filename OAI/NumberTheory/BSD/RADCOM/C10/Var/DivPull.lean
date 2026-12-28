/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivLip
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak divergence pullback along affine maps

For a lifted field `F = L ∘ G`, pull back the divergence bound to `G ∘ g`
along `g y = a + L y`. No rank restriction on L.
Mollify `G`. For smooth fields the two divergences are the same trace, since
`tr (G' ∘ L) = tr (L ∘ G')`, and the weak bound for `F` tested on a translated
bump is a pointwise bound for the mollified field.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.DivBound
open Set Topology Filter MeasureTheory Convolution

variable
  {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω : Set E} {s : Set Y} {F : E → E} {G : E → Y} {c : E → ℝ}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]

/-! Affine pullback by mollification. -/

section
open ContinuousLinearMap
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The divergence of a mollified field along the affine map `y ↦ a + L y`.
The derivative is the integral over `z` of the rank-one maps `v ↦ k' (L v) • H z`, whose traces are
`k' (L (H z))`. Here `k'` is the derivative of `k` at `a + L y - z`. -/
private lemma hasDivAt_mollify {k : E → ℝ} (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k)
    {H : E → Y} (hH : LocallyIntegrable H μ) (a : E) (L : Y →L[ℝ] E) (y : Y) :
    HasDivAt (fun y => (k ⋆[lsmul ℝ ℝ, μ] H) (a + L y))
      (∫ z, fderiv ℝ k (a + L y - z) (L (H z)) ∂μ) y := by
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  have hd := (hc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hk hH (a + L y)).comp y
    (L.hasFDerivAt.const_add a)
  convert (HasDivAt.of_hasFDerivAt hd :
    HasDivAt (fun y => (k ⋆[lsmul ℝ ℝ, μ] H) (a + L y)) _ y) using 1
  symm
  let T : (E →L[ℝ] Y) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => LinearMap.trace ℝ Y (M ∘L L).toLinearMap
      map_add' := fun M N => by rw [add_comp]; exact map_add (LinearMap.trace ℝ Y) _ _
      map_smul' := fun r M => by rw [smul_comp]; exact map_smul (LinearMap.trace ℝ Y) r _ }
  have hi := ((hc.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL E)
    (hk.continuous_fderiv one_ne_zero) hH (a + L y)).integrable_swap
  change T _ = _
  rw [convolution_eq_swap, ← T.integral_comp_comm hi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact LinearMap.trace_smulRight ((fderiv ℝ k (a + L y - z)) ∘L L).toLinearMap (H z)

/-- The weak bound, tested on a translated and reflected bump. -/
private lemma mollify_le (h : DivBound Ω F c) {k : E → ℝ} {x : E}
    (ht : Test Ω (fun z => k (x - z))) (hk : Differentiable ℝ k) :
    ∫ z, fderiv ℝ k (x - z) (F z) ∂μ ≤ (k ⋆[lsmul ℝ ℝ, μ] c) x := by
  have hd z : fderiv ℝ (fun z => k (x - z)) z = -fderiv ℝ k (x - z) := by
    have := (hk (x - z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub x)
    exact this.fderiv.trans (by ext v; simp)
  have hF : Integrable (fun z => -fderiv ℝ k (x - z) (F z)) μ :=
    (ht.integrable (μ := μ) h.continuousOn (c := fun _ => 0) continuousOn_const).congr
      (Eventually.of_forall fun z => by simp [pairing, hd])
  have hc : Integrable (fun z => k (x - z) * c z) μ :=
    (ht.integrable (μ := μ) (F := fun _ => 0) continuousOn_const h.cost).congr
      (Eventually.of_forall fun z => by simp [pairing])
  have hw := h.weak ht μ
  simp only [pairing, hd, neg_apply] at hw
  rw [integral_add hF hc, integral_neg] at hw
  rw [convolution_lsmul_swap]
  simp only [smul_eq_mul]
  linarith

end

open ContinuousLinearMap in
/-- Pull back local bounds. A single mollifier works across each compact test support
once its radius is smaller than a Lebesgue number of the image cover. -/
private lemma pull_of_local (a : E) (L : Y →L[ℝ] E)
    (hG : ContinuousOn G Ω) (hc : ContinuousOn c Ω)
    (h : ∀ x ∈ interior Ω, ∃ U ∈ 𝓝 x, DivBound U (fun z => L (G z)) c)
    (hmap : MapsTo (fun y => a + L y) s (interior Ω)) :
    DivBound s (fun y => G (a + L y)) (fun y => c (a + L y)) := by
  have hg : Continuous fun y => a + L y := by fun_prop
  have hm : MapsTo (fun y => a + L y) s Ω := fun _ hy => interior_subset (hmap hy)
  refine ⟨hG.comp hg.continuousOn hm, hc.comp hg.continuousOn hm, ?_⟩
  intro φ hφ _ _ ν _
  borelize E
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace Y := FiniteDimensional.proper_real Y
  let μ : Measure E := .addHaar
  -- Extend both fields continuously from a compact neighborhood of the image.
  obtain ⟨t, ht, hφt, hts⟩ := exists_compact_between hφ.compact isOpen_interior hφ.loc
  have him := (hmap.mono_left (hts.trans interior_subset)).image_subset
  obtain ⟨K, hK, htK, hKΩ⟩ := exists_compact_between (ht.image hg) isOpen_interior him
  let : TietzeExtension (Y × ℝ) := .of_tvs ℝ
  obtain ⟨H, hH⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨_, ((hG.prodMk hc).mono (hKΩ.trans interior_subset)).domRestrict⟩ : C(K, Y × ℝ))
  have agree (z) (hz : z ∈ K) : H z = (G z, c z) := ContinuousMap.congr_fun hH ⟨z, hz⟩
  have hA := H.continuous.fst
  have hc' := H.continuous.snd
  have iA := hA.locallyIntegrable (μ := μ)
  choose U hU hd using fun x : (fun y => a + L y) '' t => h x (him x.prop)
  obtain ⟨δ, hδ, cover⟩ := lebesgue_number_lemma_of_metric (ht.image hg)
    (c := fun x => interior (U x ∩ K)) (fun _ => isOpen_interior) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr
        (inter_mem (hU ⟨x, hx⟩) (mem_interior_iff_mem_nhds.mp (htK hx)))⟩)
  let b (n : ℕ) : ContDiffBump (0 : E) :=
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound : ∀ᶠ n in atTop, DivBound t
      (fun y => ((b n).normed μ ⋆[lsmul ℝ ℝ, μ] (fun z => (H z).1)) (a + L y))
      (fun y => ((b n).normed μ ⋆[lsmul ℝ ℝ, μ] (fun z => (H z).2)) (a + L y)) := by
    filter_upwards [hb.eventually (gt_mem_nhds hδ)] with n hn
    have hk : ContDiff ℝ 1 ((b n).normed μ) := (b n).contDiff_normed
    have hcomp := (b n).hasCompactSupport_normed (μ := μ)
    refine of_ae ?_ ?_ fun _ _ => Eventually.of_forall fun y hy => ?_
    · exact ((hcomp.contDiff_convolution_left _ hk iA).comp
        (contDiff_const.add L.contDiff)).locallyLipschitz.locallyLipschitzOn
    · exact ((hcomp.contDiff_convolution_left _ hk
        (hc'.locallyIntegrable (μ := μ))).continuous.comp hg).continuousOn
    · rw [(hasDivAt_mollify μ hk hcomp iA a L y).trace]
      obtain ⟨x, hx⟩ := cover (a + L y) ⟨y, interior_subset hy, rfl⟩
      have hloc : DivBound (U x ∩ K) (fun z => L (H z).1) (fun z => (H z).2) :=
        ((hd x).restrict inter_subset_left).congr
          (fun z hz => by rw [agree z hz.2]) (fun z hz => by rw [agree z hz.2])
      refine mollify_le μ hloc ⟨hk.comp (contDiff_const.sub contDiff_id),
        fun z => (b n).nonneg_normed _, hcomp.comp_homeomorph (Homeomorph.subLeft _), ?_⟩
        (hk.differentiable one_ne_zero)
      refine (closure_minimal (t := Metric.closedBall (a + L y) (b n).rOut) (fun z hz => ?_)
        Metric.isClosed_closedBall).trans ((Metric.closedBall_subset_ball hn).trans hx)
      have := (b n).support_normed_eq (μ := μ) ▸ (show a + L y - z ∈ Function.support _ from hz)
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
      exact (mem_ball_zero_iff.mp this).le
  have hpath (y : Y) : Tendsto (fun p : ℕ × Y => a + L p.2) (atTop ×ˢ 𝓝[t] y) (𝓝 (a + L y)) :=
    (hg.tendsto y).comp (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have lim : DivBound t (fun y => (H (a + L y)).1) (fun y => (H (a + L y)).2) :=
    of_tendsto hbound
      (fun y _ => ContDiffBump.convolution_tendsto_right (hb.comp tendsto_fst)
        (.of_forall fun _ => hA.aestronglyMeasurable) ((hA.tendsto _).comp tendsto_snd) (hpath y))
      (fun y _ => ContDiffBump.convolution_tendsto_right (hb.comp tendsto_fst)
        (.of_forall fun _ => hc'.aestronglyMeasurable) ((hc'.tendsto _).comp tendsto_snd) (hpath y))
  have eq (y) (hy : y ∈ t) := agree (a + L y) (interior_subset (htK ⟨y, hy, rfl⟩))
  exact (lim.congr (fun y hy => congrArg Prod.fst (eq y hy))
    (fun y hy => congrArg Prod.snd (eq y hy))).weak { hφ with loc := hφt } ν

/-! Locality of the divergence bound. -/

lemma of_local (hF : ContinuousOn F Ω) (hc : ContinuousOn c Ω)
    (h : ∀ x ∈ interior Ω, ∃ s ∈ 𝓝 x, DivBound s F c) :
    DivBound Ω F c := by
  have hi : DivBound (interior Ω) F c := by
    simpa only [zero_add, ContinuousLinearMap.id_apply] using
      pull_of_local (s := interior Ω) 0 (ContinuousLinearMap.id ℝ E) hF hc h
        (fun _ hx => by simpa only [zero_add, ContinuousLinearMap.id_apply] using hx)
  refine ⟨hF, hc, ?_⟩
  intro φ hφ _ _ μ _
  exact hi.weak { hφ with loc := by rw [interior_interior]; exact hφ.loc } μ

lemma of_local_add (hF : ContinuousOn F Ω) (hc : ContinuousOn c Ω)
    (h : ∀ x ∈ interior Ω, ∀ ε > (0:ℝ), ∃ s ∈ 𝓝 x, DivBound s F (fun y => c y + ε)) :
    DivBound Ω F c := by
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), DivBound Ω F (fun y => c y + ε) :=
    eventually_mem_nhdsWithin.mono fun ε hε =>
      of_local hF (hc.add continuousOn_const) (fun x hx => h x hx ε hε)
  refine of_tendsto he (fun x hx => (hF x hx).tendsto.comp tendsto_snd) (fun x hx => ?_)
  rw [← add_zero (c x)]
  exact ((hc x hx).tendsto.comp tendsto_snd).add (tendsto_fst.mono_right nhdsWithin_le_nhds)

/-- Affine pullback when the field lifts. -/
lemma pull (h : DivBound Ω F c) (a : E) (L : Y →L[ℝ] E)
    (hG : ContinuousOn G Ω) (hlift : ∀ x ∈ Ω, L (G x) = F x)
    (hmap : MapsTo (fun y => a + L y) s (interior Ω)) :
    DivBound s (fun y => G (a + L y)) (fun y => c (a + L y)) := by
  refine pull_of_local a L hG h.cost (fun x hx => ?_) hmap
  exact ⟨Ω, mem_interior_iff_mem_nhds.mp hx,
    h.congr (fun z hz => (hlift z hz).symm) (fun _ _ => rfl)⟩

/-- On each compact set of directions, the difference quotients inherit the
weak bound by affine pullback. Their limit is the derivative with cost `c x`. -/
private lemma tangent (h : DivBound Ω F c) {x : E} (hx : x ∈ interior Ω)
    (hd : DifferentiableAt ℝ F x) {K : Set E} (hK : IsCompact K) :
    DivBound K (fderiv ℝ F x) (fun _ => c x) := by
  have hmap : ∀ᶠ t : ℝ in 𝓝 0, MapsTo (fun y => x + t • y) K (interior Ω) := by
    refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : Continuous (fun p : ℝ × E => x + p.1 • p.2) := by fun_prop
    exact hc.continuousAt.eventually (isOpen_interior.eventually_mem (by simpa using hx))
  let l := 𝓝[≠] (0 : ℝ)
  have hq : ∀ᶠ t in l, DivBound K (fun y => t⁻¹ • (F (x + t • y) - F x))
      (fun y => c (x + t • y)) := by
    have hsub : DivBound Ω (fun z => F z - F x) c := by
      simpa only [sub_eq_add_neg, add_zero] using h.add (const (-F x))
    filter_upwards [hmap.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    exact hsub.pull x (t • ContinuousLinearMap.id ℝ E) (G := fun z => t⁻¹ • (F z - F x))
      (continuousOn_const.smul hsub.continuousOn) (fun z _ => smul_inv_smul₀ ht0 _) ht
  have step (y : E) : Tendsto (fun p => p.1 • p.2) (l ×ˢ 𝓝[K] y) (𝓝 (0 : E)) := by
    have ht : Tendsto Prod.fst (l ×ˢ 𝓝[K] y) (𝓝 0) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    simpa using ht.smul (tendsto_snd.mono_right nhdsWithin_le_nhds)
  refine of_tendsto hq ?_ ?_
  · intro y _
    refine hd.hasFDerivAt.hasFDerivWithinAt.lim (s := univ) (c := fun p => p.1⁻¹)
      (step y) (Eventually.of_forall fun _ => trivial) ?_
    refine (tendsto_snd.mono_right nhdsWithin_le_nhds).congr' ?_
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p hp
    exact (inv_smul_smul₀ hp p.2).symm
  · intro y _
    have hc := h.cost.continuousAt (mem_interior_iff_mem_nhds.mp hx)
    exact hc.tendsto.comp (by simpa using (step y).const_add x)

/-- Weak bound implies pointwise bound at any differentiability point. -/
lemma le (h : DivBound Ω F c) {x : E} (hx : x ∈ interior Ω)
    {t : ℝ} (hd : HasDivAt F t x) : t ≤ c x := by
  borelize E
  let μ : Measure E := .addHaar
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let K := Metric.closedBall (0 : E) 3
  have hb : Test K (b.normed μ) := by
    refine ⟨b.contDiff_normed, b.nonneg_normed, b.hasCompactSupport_normed, ?_⟩
    rw [b.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (by norm_num [b])).trans
      Metric.ball_subset_interior_closedBall
  -- Cancel the linear field and test the remaining constant against a bump of mass one.
  let L := fderiv ℝ F x
  have hneg : DivBound K (fun y => -L y) (fun _ => -t) := by
    rw [← hd.trace]
    exact of_contDiff L.contDiff.neg continuousOn_const fun _ _ =>
      (HasDivAt.of_hasFDerivAt L.hasFDerivAt).neg
  have ht := h.tangent hx hd.differentiableAt (isCompact_closedBall (0 : E) 3)
  have hw := (ht.add hneg).weak hb μ
  simpa [L, pairing, integral_mul_const, b.integral_normed, ← sub_eq_add_neg] using hw

end OAI.NumberTheory.BSD.RADCOM.DivBound
