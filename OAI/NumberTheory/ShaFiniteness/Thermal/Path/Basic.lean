/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Core
public import OAI.NumberTheory.HeckeWeil.AR.Gap
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
## Tracks (finite-step flags) and sorted error
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal

open MeasureTheory Filter OAI.NumberTheory.HeckeWeil.AR

/-- A bounded nonincreasing track through a lattice. -/
structure Track (L : Type*) [Lattice L] [BoundedOrder L] where
  atZ : ℝ → L
  anti : Antitone atZ
  finite : (Set.range atZ).Finite
  low : ∀ᶠ z in atBot, atZ z = ⊤
  high : ∀ᶠ z in atTop, atZ z = ⊥

namespace Track

variable {L : Type*} [Lattice L] [BoundedOrder L]

instance : CoeFun (Track L) (fun _ => ℝ → L) := ⟨atZ⟩

variable (X : Track L)

@[simps]
def pair (Y : Track L) : Track (L × L) where
  atZ z := (X z, Y z)
  anti _ _ h := ⟨X.anti h, Y.anti h⟩
  finite := (X.finite.prod Y.finite).subset (by rintro _ ⟨z, rfl⟩; exact ⟨⟨z, rfl⟩, ⟨z, rfl⟩⟩)
  low := X.low.mp <| Y.low.mono <| fun _ h₂ h₁ => Prod.ext h₁ h₂
  high := X.high.mp <| Y.high.mono <| fun _ h₂ h₁ => Prod.ext h₁ h₂

lemma fiber (x) : MeasurableSet {z | X z = x} :=
  ((Set.ordConnected_singleton (a := x)).preimage_anti X.anti).measurableSet

lemma locally {F : ℝ → L → ℝ} (cont : ∀ x, Continuous (fun z => F z x)) :
    LocallyIntegrable (fun z => F z (X z)) := by
  classical
  have eq : (fun z => F z (X z)) =
      (fun z => ∑ x ∈ X.finite.toFinset, {w | X w = x}.indicator (fun w => F w x) z) := by
    ext z; simp [Set.indicator]
  rw [eq]
  exact locallyIntegrable_finsetSum _ fun x _ =>
    (cont x).locallyIntegrable.indicator (X.fiber x)

private lemma integrable_of_ends {f : ℝ → ℝ} (hf : LocallyIntegrable f)
    (low : ∀ᶠ z in atBot, f z = 0) (high : ∀ᶠ z in atTop, f z = 0) : Integrable f := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp low
  obtain ⟨b, hb⟩ := eventually_atTop.mp high
  have hs : Function.support f ⊆ Set.Icc a b := fun z hz =>
    ⟨le_of_not_gt fun h => hz (ha z h.le), le_of_not_gt fun h => hz (hb z h.le)⟩
  exact (integrableOn_iff_integrable_of_support_subset hs).mp (hf.integrableOn_isCompact isCompact_Icc)

lemma integrable {F : ℝ → L → ℝ} (cont : ∀ x, Continuous (fun z => F z x))
    (low : ∀ᶠ z in atBot, F z ⊤ = 0) (high : ∀ᶠ z in atTop, F z ⊥ = 0) :
    Integrable (fun z => F z (X z)) :=
  integrable_of_ends (X.locally cont)
    ((X.low.and low).mono fun z h => (congrArg (F z) h.1).trans h.2)
    ((X.high.and high).mono fun z h => (congrArg (F z) h.1).trans h.2)

lemma cross (Y : Track L) (f : L → L → ℝ) (low : f ⊤ ⊤ = 0) (high : f ⊥ ⊥ = 0) :
    Integrable (fun z => f (X z) (Y z)) :=
  (X.pair Y).integrable (F := fun _ xy => f xy.1 xy.2) (fun _ => continuous_const)
    (Eventually.of_forall fun _ => low) (Eventually.of_forall fun _ => high)

@[simps]
def later (t : ℝ) : Track L where
  atZ z := X (z + t)
  anti _ _ h := X.anti (add_le_add_left h t)
  finite := X.finite.subset (by rintro _ ⟨z, rfl⟩; exact ⟨z + t, rfl⟩)
  low := (tendsto_atBot_add_const_right _ _ tendsto_id).eventually X.low
  high := (tendsto_atTop_add_const_right _ _ tendsto_id).eventually X.high

lemma shift (v : Val L) {t : ℝ} (t0 : 0 ≤ t) :
    (∫ z, v.gap (X z) (X.later t z)) = t * (v ⊤ - v ⊥) := by
  -- Remove the step with the same two ends. The remainder has compact support,
  -- and its integral cancels against the integral of its translate.
  let f z := v (X z) - v ⊥ - (Set.Iic 0).indicator (fun _ => v ⊤ - v ⊥) z
  have hf : Integrable f := integrable_of_ends
    ((X.locally (F := fun _ x => v x - v ⊥) (fun _ => continuous_const)).sub
      (continuous_const.locallyIntegrable.indicator measurableSet_Iic))
    ((X.low.and (eventually_le_atBot 0)).mono fun z h => by simp [f, Set.indicator, h.1, h.2])
    ((X.high.and (eventually_gt_atTop 0)).mono fun z h => by simp [f, Set.indicator, h.1, h.2.not_ge])
  have eq (z) : v.gap (X z) (X.later t z) = (f z - f (z + t)) +
      (Set.Ioc (-t) 0).indicator (fun _ => v ⊤ - v ⊥) z := by
    change v.gap (X z) (X (z + t)) = _
    rw [v.gap_of_ge (X.anti (le_add_of_nonneg_right t0))]
    simp only [f, Set.indicator_apply, Set.mem_Ioc, Set.mem_Iic]
    grind
  simp_rw [eq]
  rw [integral_add, integral_sub hf (hf.comp_add_right t), integral_add_right_eq_self,
    integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (neg_nonpos.mpr t0)]
  · simp
  · exact hf.sub (hf.comp_add_right t)
  · exact continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc

end Track
end OAI.NumberTheory.ShaFiniteness.Thermal
