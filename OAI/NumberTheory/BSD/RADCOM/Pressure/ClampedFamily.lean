/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Clamped

/-!
# Restriction of a family of pressures

Restriction to a fixed interval preserves continuity and scaling even when the
regular locus varies. For continuity the endpoints alone control the difference
between a fixed soft barrier and the hard one, uniformly near each parameter.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology DistRank

variable {L ι : Type*} [ValLat L] [OrderBot L] [LenZero L] [PseudoMetricSpace L]
  [DistRank L] [Fintype ι] {p : Pens ι L} {a b : L}

lemma continuous_restricted_P {X : Type*} [TopologicalSpace X]
    {D : X → Deg L ℝ} {t : X → ℝ} {v : L → Prop}
    (h : ∀ x, (D x).RelativeLaw) (hp : p.Nonneg) (hab : a ≤ b)
    (ha : v a) (hb : v b) (reg : ∀ x, (D x).Reg a ∧ (D x).Reg b)
    (cl : Continuous fun x => (D x).pObj p (t x) a)
    (cr : Continuous fun x => (D x).pObj p (t x) b)
    (cc : ∀ R ≥ 0, ∀ {u z}, v u → v z →
      Continuous fun x => (D x).clamped p (t x) u z R) :
    Continuous fun x => ((D x).restrict (· ∈ Icc a b)).P p (t x) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨hl, hr⟩ := reg x
  have lim := (h x).tendsto_clamped hl hr hab hp (t x)
  refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have pin {u} (hu : (D x).Reg u) :
        Tendsto (fun R => (D x).clamped p (t x) u u R - (D x).pObj p (t x) u) atTop (𝓝 0) := by
      simpa using ((h x).tendsto_clamped_diag hu hp (t x)).sub_const ((D x).pObj p (t x) u)
    have below := (lim.sub (pin hr)).sub (pin hl)
    rw [sub_zero, sub_zero] at below
    obtain ⟨R, hR, hlt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (below.eventually (lt_mem_nhds hy))).exists
    have low := ((cc R hR ha hb).sub ((cc R hR hb hb).sub cr)).sub ((cc R hR ha ha).sub cl)
    filter_upwards [(low.tendsto x).eventually (lt_mem_nhds hlt)] with z hz
    exact hz.trans_le (sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr
      ((h z).clamped_bound hp (reg z).1 (reg z).2 hab _ _)))
  · obtain ⟨R, hR, hgt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (lim.eventually (gt_mem_nhds hy))).exists
    filter_upwards [((cc R hR ha hb).tendsto x).eventually (gt_mem_nhds hgt)] with z hz
    exact lt_of_le_of_lt ((h z).restrict_le_clamped ⟨a, (reg z).1, le_rfl, hab⟩ p _ R) hz

lemma scale_restricted_P {D D' : Deg L ℝ} {c : ℝ}
    (h : D.RelativeLaw) (h' : D'.RelativeLaw) (hp : p.Nonneg) (hab : a ≤ b)
    (ha : D.Reg a) (hb : D.Reg b) (ha' : D'.Reg a) (hb' : D'.Reg b)
    (hc : 0 < c) (t : ℝ) (eq : ∀ R ≥ 0,
      D'.P (((p.push R a).push R b).scale c) (c * (t + R)) =
        c * D.P ((p.push R a).push R b) (t + R)) :
    (D'.restrict (· ∈ Icc a b)).P (p.scale c) (c * t) =
      c * (D.restrict (· ∈ Icc a b)).P p t := by
  have lim := (h'.tendsto_clamped ha' hb' hab (hp.scale hc.le) (c * t)).comp
    (tendsto_id.const_mul_atTop hc)
  refine tendsto_nhds_unique_of_eventuallyEq lim
    ((h.tendsto_clamped ha hb hab hp t).const_mul c) ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [Function.comp_apply, clamped, id_eq, ← Pens.scale_push, ← mul_add, eq R hR]
  ring

end OAI.NumberTheory.BSD.RADCOM.Deg
