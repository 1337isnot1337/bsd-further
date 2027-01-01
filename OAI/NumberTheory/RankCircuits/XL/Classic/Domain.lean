/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Hall
public import OAI.NumberTheory.RankCircuits.OrbitDomain
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! A measurable adelic modular domain, of finite covolume. Right translation. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
namespace Floor
open MeasureTheory Set TopologicalSpace Topology Auto UpperHalfPlane ModularGroup
open scoped ENNReal

open MeasurableSpace

def seed : X → ℝ := embeddingReal _ ∘ mapNatBool X

def tiled : Set X := {x | x ∈ box ∧ ∀ g : QG, g • x ∈ box → seed x ≤ seed (g • x)}

private theorem tiled_min : MeasurableSet tiled ∧ ∀ x : X, ∃! g : QG, g • x ∈ tiled := by
  have ms : Measurable seed := (measurable_embeddingReal _).comp (measurable_mapNatBool X)
  have inj : Function.Injective seed :=
    (measurableEmbedding_embeddingReal _).injective.comp (injective_mapNatBool X)
  apply OrbitDomain.orbit_min (G := QG) measurableBox ms
  · intro x _ g _ heq
    apply free x
    exact (inj heq).symm.trans (one_smul QG x).symm
  intro x
  obtain ⟨g, hg⟩ := coverBox x
  refine ⟨seed (g • x), ?_, g, hg, le_rfl⟩
  -- A return h from g • x gives the return h * g from x.
  refine ((finiteReturns hg).image (fun h => h * g)).subset ?_
  rintro j ⟨hj, _⟩
  refine ⟨j * g⁻¹, ?_, inv_mul_cancel_right j g⟩
  change (j * g⁻¹) • (g • x) ∈ box
  rwa [mul_smul, inv_smul_smul]

theorem measurableTiled : MeasurableSet tiled := tiled_min.1

theorem inTiled (x : X) : ∃! g : QG, g • x ∈ tiled := tiled_min.2 x

theorem domain : IsFundamentalDomain QG tiled μ := .mk' measurableTiled.nullMeasurableSet inTiled

theorem finiteTiled : μ tiled < ∞ := lt_of_le_of_lt (measure_mono (fun _ h => h.1)) finiteBox

theorem posTiled : μ tiled ≠ 0 := domain.measure_ne_zero (NeZero.ne _)

def shift (k : GA) : X ≃ₜ X := (Homeomorph.refl ℍ).prodCongr (Homeomorph.mulRight k)

theorem shift_smul (k : GA) (g : QG) (x : X) : shift k (g • x) = g • shift k x :=
  Prod.ext rfl (mul_assoc ..)

theorem domain_shift (k : GA) : IsFundamentalDomain QG (shift k ⁻¹' tiled) μ :=
  OrbitDomain.preimage_domain measurableTiled inTiled (shift k).measurable (shift_smul k)

theorem preserving (k : GA) : MeasurePreserving (shift k) μ μ := by
  have hm := (shift k).measurable
  have hm' : Measure.map (shift k) μ = Measure.modularCharacterFun k • μ := by
    change Measure.map (Prod.map id (· * k)) (volume.prod Measure.haar) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_id'.mul_const k), Measure.map_id,
      Measure.map_right_mul_eq_modularCharacterFun_smul, Measure.prod_smul_right]
  have hv := (domain_shift k).measure_eq domain
  rw [← Measure.map_apply hm measurableTiled, hm', Measure.smul_apply] at hv
  have one : Measure.modularCharacterFun k = 1 := by
    apply ENNReal.coe_injective
    apply ENNReal.mul_left_inj posTiled finiteTiled.ne |>.mp
    rw [ENNReal.coe_one, one_mul]
    exact hv
  rw [one, one_smul] at hm'
  exact ⟨hm, hm'⟩

variable {f : X → ℂ}

theorem integral_shift (hf : ∀ g : QG, ∀ x, f (g • x) = f x) (k : GA)
    : ∫ x in tiled, f (shift k x) ∂μ = ∫ x in tiled, f x ∂μ := by
  have hf' (g : QG) (x) : f (shift k (g • x)) = f (shift k x) := by rw [shift_smul, hf]
  exact (domain.setIntegral_eq (domain_shift k) hf').trans
    ((preserving k).setIntegral_preimage_emb (shift k).toMeasurableEquiv.measurableEmbedding f _)

open Filter
theorem ae_zero
    (hf : ∀ g : QG, ∀ x, f (g • x) = f x) (hc : Continuous f) (ha : f =ᵐ[μ.restrict tiled] 0)
    : f = 0 := by
  rw [← hc.ae_eq_iff_eq μ continuous_zero, EventuallyEq, ae_iff, domain.measure_eq_tsum]
  rw [EventuallyEq, ae_iff, Measure.restrict_apply' measurableTiled] at ha
  refine ENNReal.tsum_eq_zero.mpr fun g => measure_mono_null ?_ ha
  rintro _ ⟨⟨x, hx, rfl⟩, ht⟩
  exact ⟨by simpa [hf] using hx, ht⟩

end Floor
end OAI.NumberTheory.RankCircuits.XL.Classic
