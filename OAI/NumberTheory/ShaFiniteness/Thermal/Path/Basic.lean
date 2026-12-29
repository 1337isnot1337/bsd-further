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

private lemma support_Ioc {f : ℝ → ℝ} {a b : ℝ}
    (low : ∀ z ≤ a, f z = 0) (high : ∀ z ≥ b, f z = 0) :
    Function.support f ⊆ Set.Ioc a b := by
  intro z hz
  exact ⟨lt_of_not_ge fun h => hz (low z h), le_of_not_gt fun h => hz (high z h.le)⟩

lemma integrable {F : ℝ → L → ℝ} (cont : ∀ x, Continuous (fun z => F z x))
    (low : ∀ᶠ z in atBot, F z ⊤ = 0) (high : ∀ᶠ z in atTop, F z ⊥ = 0) :
    Integrable (fun z => F z (X z)) := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp (X.low.and low)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (X.high.and high)
  have hs : Function.support (fun z => F z (X z)) ⊆ Set.Ioc a b :=
    support_Ioc (fun z hz => (congrArg (F z) (ha z hz).1).trans (ha z hz).2)
      (fun z hz => (congrArg (F z) (hb z hz).1).trans (hb z hz).2)
  exact (integrableOn_iff_integrable_of_support_subset (hs.trans Set.Ioc_subset_Icc_self)).mp
    ((X.locally cont).integrableOn_isCompact isCompact_Icc)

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

open intervalIntegral in
lemma shift (v : Val L) {t : ℝ} (t0 : 0 ≤ t) :
    (∫ z, v.gap (X z) (X.later t z)) = t * (v ⊤ - v ⊥) := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp X.low
  obtain ⟨b, hb⟩ := eventually_atTop.mp X.high
  let f := fun z => v (X z)
  have anti : Antitone f := v.mono.comp_antitone X.anti
  have hs : Function.support (fun z => f z - f (z + t)) ⊆ Set.Ioc (a - t) b := by
    apply support_Ioc
    · intro z hz
      simp only [f, ha z (hz.trans (sub_le_self _ t0)), ha _ (le_sub_iff_add_le.mp hz), sub_self]
    · intro z hz
      simp only [f, hb z hz, hb _ (hz.trans (le_add_of_nonneg_right t0)), sub_self]
  -- Subtracting the translated interval leaves only the two constant ends.
  have left : (∫ z in a - t..a, f z) = ∫ _ in a - t..a, v ⊤ :=
    integral_congr_Ioo_of_le (sub_le_self _ t0) fun z hz => congrArg v (ha z hz.2.le)
  have right : (∫ z in b..b + t, f z) = ∫ _ in b..b + t, v ⊥ :=
    integral_congr_Ioo_of_le (le_add_of_nonneg_right t0) fun z hz => congrArg v (hb z hz.1.le)
  have gap (z) : v.gap (X z) (X.later t z) = f z - f (z + t) :=
    v.gap_of_ge (X.anti (le_add_of_nonneg_right t0))
  have shifted : Antitone (fun z => f (z + t)) := v.mono.comp_antitone (X.later t).anti
  simp_rw [gap]
  rw [← integral_eq_integral_of_support_subset hs,
    intervalIntegral.integral_sub anti.intervalIntegrable shifted.intervalIntegrable,
    integral_comp_add_right f, sub_add_cancel]
  rw [integral_interval_sub_interval_comm anti.intervalIntegrable anti.intervalIntegrable
    anti.intervalIntegrable, left, right]
  simp only [intervalIntegral.integral_const, sub_sub_cancel, add_sub_cancel_left,
    smul_eq_mul, mul_sub]

end Track
end OAI.NumberTheory.ShaFiniteness.Thermal
