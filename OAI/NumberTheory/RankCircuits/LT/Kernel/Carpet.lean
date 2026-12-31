/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open Filter Topology MeasureTheory
open scoped ENNReal

variable {G Γ : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A positive partition of unity on each orbit. -/
structure Carpet (p : Γ →* G) where
  w : G → ℝ≥0∞
  meas : Measurable w
  pos (x : G) : w x ≠ 0
  total (x : G) : ∑' γ, w (p γ * x) = 1

namespace Carpet

omit [MeasurableSpace G] in
open scoped Pointwise in
/-- A compact set meets each orbit for at most a fixed number of group elements. -/
lemma compact_orbit_bound [IsTopologicalGroup G] (p : Γ →* G)
    (hd : ∀ C : Set G, IsCompact C → (p ⁻¹' C).Finite) {U : Set G} (hU : IsCompact U) :
    ∃ N : ℕ, ∀ y, ∃ L : Finset Γ, L.card ≤ N ∧ ∀ γ, p γ * y ∈ U → γ ∈ L := by
  classical
  -- Relative to one hit, all other hits lie over U * U⁻¹.
  have h := hd _ (hU.mul hU.inv)
  refine ⟨h.toFinset.card, fun y => ?_⟩
  by_cases e : ∃ γ, p γ * y ∈ U
  · obtain ⟨γ, hγ⟩ := e
    refine ⟨h.toFinset.image (· * γ), Finset.card_image_le, fun δ hδ =>
      Finset.mem_image.mpr ⟨δ * γ⁻¹, h.mem_toFinset.mpr
        ⟨_, hδ, _, Set.inv_mem_inv.mpr hγ, ?_⟩, inv_mul_cancel_right ..⟩⟩
    beta_reduce
    rw [map_mul, map_inv]
    group
  · exact ⟨∅, by simp, fun γ hγ => (e ⟨γ, hγ⟩).elim⟩

variable [Countable Γ] [BorelSpace G] [IsTopologicalGroup G]

lemma exists_carpet [T2Space G] [SigmaCompactSpace G] (p : Γ →* G)
    (hd : ∀ C : Set G, IsCompact C → (p ⁻¹' C).Finite) : Nonempty (Carpet p) := by
  -- Choose positive weights so that the weighted orbit bounds have finite sum.
  obtain ⟨C, hc, hall⟩ := isSigmaCompact_univ (X := G)
  choose N bound using fun i => compact_orbit_bound p hd (hc i)
  obtain ⟨w, hw, finite⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable ENNReal.top_ne_zero
    (fun i => (N i : ℝ≥0∞)) (fun _ => ENNReal.natCast_ne_top _)
  let term i := (C i).indicator (fun _ => (w i : ℝ≥0∞))
  let f x := ∑' i, term i x
  have mf : Measurable f := Measurable.tsum fun i =>
    measurable_const.indicator (hc i).measurableSet
  have pf x : 0 < f x := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hall.symm ▸ Set.mem_univ x)
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum i)
    rw [show term i x = w i from Set.indicator_of_mem hi _]
    exact ENNReal.coe_pos.mpr (hw i)
  let total x := ∑' γ, f (p γ * x)
  have fin x : total x ≠ ∞ := by
    unfold total f
    rw [ENNReal.tsum_comm]
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) finite).ne
    obtain ⟨L, hL, hit⟩ := bound i x
    have outside (γ) (hγ : γ ∉ L) : term i (p γ * x) = 0 :=
      Set.indicator_of_notMem (mt (hit γ) hγ) _
    rw [tsum_eq_sum outside]
    calc
      _ ≤ ∑ _γ ∈ L, (w i : ℝ≥0∞) :=
        Finset.sum_le_sum fun γ _ =>
          Set.indicator_le_self (C i) (fun _ => (w i : ℝ≥0∞)) (p γ * x)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_left (Nat.cast_le.mpr hL) _
  -- The orbit sum is positive and invariant, so it is a common denominator.
  have pos x : total x ≠ 0 :=
    (lt_of_lt_of_le (pf _) (ENNReal.le_tsum (f := fun γ => f (p γ * x)) 1)).ne'
  have mtot : Measurable total := Measurable.tsum fun γ =>
    mf.comp (continuous_const.mul continuous_id').measurable
  refine ⟨fun x => f x / total x, mf.div mtot,
    fun x => (ENNReal.div_pos (pf x).ne' (fin x)).ne', fun x => ?_⟩
  have inv (γ : Γ) : total (p γ * x) = total x := by
    simpa [total, mul_assoc] using (Equiv.mulRight γ).tsum_eq (fun δ => f (p δ * x))
  simp only [inv, div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact ENNReal.div_self (pos x) (fin x)

variable {p : Γ →* G} (c : Carpet p) (μ : Measure G)

@[expose]
def area : Measure G := μ.withDensity c.w

omit [Countable Γ] [BorelSpace G] [IsTopologicalGroup G] in
lemma positive [μ.IsOpenPosMeasure] : (c.area μ).IsOpenPosMeasure := by
  have hab : μ ≪ c.area μ := withDensity_absolutelyContinuous' c.meas.aemeasurable
    (Eventually.of_forall c.pos)
  exact ⟨fun U ho hne hz => (ho.measure_pos μ hne).ne' (hab hz)⟩

variable [μ.IsMulLeftInvariant]

lemma sum_lintegral {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∑' γ, ∫⁻ x, f (p γ * x) ∂(c.area μ)) = ∫⁻ x, f x ∂μ := by
  have term γ :
      (∫⁻ x, f (p γ * x) ∂(c.area μ)) = ∫⁻ x, c.w (p (γ⁻¹) * x) * f x ∂μ := by
    rw [area, lintegral_withDensity_eq_lintegral_mul _ c.meas (by fun_prop)]
    rw [← lintegral_mul_left_eq_self (μ := μ) _ (p γ)⁻¹]
    simp
  simp_rw [term]
  refine ((Equiv.inv Γ).tsum_eq fun γ => ∫⁻ x, c.w (p γ * x) * f x ∂μ).trans ?_
  rw [← lintegral_tsum]
  · simp_rw [ENNReal.tsum_mul_right, c.total, one_mul]
  · intro γ
    have := c.meas
    fun_prop

lemma unfold_nonneg {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∑' γ, f (p γ * x) ∂(c.area μ)) = ∫⁻ x, f x ∂μ := by
  rw [lintegral_tsum, c.sum_lintegral μ hf]
  exact fun γ => by fun_prop

lemma unfolds {f : G → ℂ} (hf : Measurable f) (hi : Integrable f μ) :
    Integrable (fun x => ∑' γ, f (p γ * x)) (c.area μ) ∧
    (∫ x, ∑' γ, f (p γ * x) ∂(c.area μ)) = ∫ x, f x ∂μ := by
  have habs : (∫⁻ x, ∑' γ, ‖f (p γ * x)‖ₑ ∂(c.area μ)) < ∞ :=
    lt_of_eq_of_lt (c.unfold_nonneg μ hf.enorm) hi.2
  refine ⟨⟨(Measurable.tsum (fun γ => by fun_prop)).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm) habs⟩, ?_⟩
  rw [lintegral_tsum (fun _ => by fun_prop)] at habs
  rw [integral_tsum (fun _ => Measurable.aestronglyMeasurable (by fun_prop)) habs.ne]
  let ν γ := Measure.map (p γ * ·) (c.area μ)
  have eqn : Measure.sum ν = μ := by
    refine Measure.ext_of_lintegral _ (fun F hF => ?_)
    rw [lintegral_sum_measure, ← c.sum_lintegral μ hF]
    exact tsum_congr (fun _ => lintegral_map hF (by fun_prop))
  calc
    _ = ∑' γ, ∫ x, f x ∂(ν γ) := tsum_congr fun _ =>
      (integral_map (by fun_prop) hf.aestronglyMeasurable).symm
    _ = _ := by rw [← integral_sum_measure (by simpa [eqn] using hi), eqn]

variable [μ.IsMulRightInvariant]

lemma right_nonneg {f : G → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ γ x, f (p γ * x) = f x) (g : G) :
    (∫⁻ x, f (x * g) ∂(c.area μ)) = ∫⁻ x, f x ∂(c.area μ) := by
  have := c.meas
  calc
    _ = ∫⁻ x, c.w x * f (x * g) ∂μ := lintegral_withDensity_eq_lintegral_mul μ c.meas (by fun_prop)
    _ = ∫⁻ x, c.w (x * g⁻¹) * f x ∂μ := by
      rw [← lintegral_mul_right_eq_self _ g⁻¹]
      simp
    _ = _ := by
      rw [← c.unfold_nonneg μ (by fun_prop)]
      simp_rw [hp, mul_assoc, ENNReal.tsum_mul_right, c.total, one_mul]

lemma right {f : G → ℂ} (hf : Measurable f) (hp : ∀ γ x, f (p γ * x) = f x) (g : G) :
    (∫ x, f (x * g) ∂(c.area μ)) = ∫ x, f x ∂(c.area μ) := by
  have hf' : Measurable (fun x => f (x * g)) := by fun_prop
  have eqn : Measure.map (fun x => f (x * g)) (c.area μ) = Measure.map f (c.area μ) := by
    refine Measure.ext_of_lintegral _ (fun F hF => ?_)
    rw [lintegral_map hF hf', lintegral_map hF hf]
    exact c.right_nonneg μ (hF.comp hf) (fun γ x => congrArg F (hp γ x)) g
  refine (integral_map hf'.aemeasurable measurable_id.aestronglyMeasurable).symm.trans ?_
  rw [eqn]
  exact integral_map hf.aemeasurable measurable_id.aestronglyMeasurable

end Carpet

end OAI.NumberTheory.RankCircuits.LT.Kernel
