/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Average

/-!
# Fee and mean fee

For an ambient bundle and cuts in its generic fiber, "fee"
is a bound on total quotient degree, **not** normalized by rank,
with built-in requirement of rationality. For families indexed by
a real parameter, we ask for integrably bounded fee almost everywhere,
with mean bound. This also gives selection of a parameter value in any
desired subinterval.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open MeasureTheory Filter

/-- Rational with cost (quotient degree) bounded above. -/
structure Fee (W : Coh) (A : W.C.Ob) (X : W.G.Cut) (M : ℝ) : Prop where
  reg : W.Reg A X
  le : W.qdeg A X ≤ M

/-- Average cost estimate on interval (0,T]. -/
def MeanFee (W : Coh) (T : ℝ) (A : W.C.Ob) (X : ℝ → W.G.Cut) (M : ℝ) : Prop :=
  ∃ f : ℝ → ℝ,
    (∀ t, 0 ≤ f t) ∧ IntegrableOn f (Set.Ioc 0 T) ∧ (∫ t in Set.Ioc 0 T, f t) ≤ T * M
      ∧ ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), W.Fee A (X t) (f t)

variable {W : Coh} {T : ℝ} {A : W.C.Ob} {X : ℝ → W.G.Cut} {M M' : ℝ}

lemma Fee.mono {Y} (h : W.Fee A Y M) (le : M ≤ M') : W.Fee A Y M' :=
  ⟨h.reg, h.le.trans le⟩

lemma MeanFee.mono (h : W.MeanFee T A X M) (hT : 0 ≤ T) (le : M ≤ M') :
    W.MeanFee T A X M' := by
  obtain ⟨f,n,i,e,a⟩ := h
  exact ⟨f,n,i,e.trans (mul_le_mul_of_nonneg_left le hT),a⟩

lemma MeanFee.ae_reg (h : W.MeanFee T A X M) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), W.Reg A (X t) := by
  obtain ⟨_,_,_,_,a⟩ := h
  exact a.mono fun _ h => h.reg

lemma MeanFee.select (h : W.MeanFee T A X M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), p t)
    (le : T * M ≤ (b - a) * M') :
    ∃ t ∈ Set.Ioo a b, p t ∧ W.Fee A (X t) M' := by
  obtain ⟨f,n,i,e,fee⟩ := h
  let s := Set.Ioo a b
  have hs : s ⊆ Set.Ioc 0 T := Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc ha hb)
  have d := sub_pos.mpr hab
  have good := (ae_restrict_mem (μ := volume) (s := s) measurableSet_Ioo).and
    (ae_mono (Measure.restrict_mono hs le_rfl) (hp.and fee))
  have hμ : volume.restrict s ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr d).ne'
  obtain ⟨t,ht,hf⟩ := exists_notMem_null_le_average hμ (i.mono_set hs) (ae_iff.mp good)
  obtain ⟨mem,pt,ft⟩ := not_not.mp ht
  refine ⟨t,mem,pt,ft.mono (hf.trans ?_)⟩
  rw [setAverage_eq, Real.volume_real_Ioo, max_eq_left d.le, smul_eq_mul, inv_mul_le_iff₀ d]
  exact (setIntegral_mono_set i (Eventually.of_forall n)
    (Eventually.of_forall hs)).trans (e.trans le)

lemma MeanFee.get (h : W.MeanFee T A X M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b)
    (le : T * M ≤ (b - a) * M') :
    ∃ t ∈ Set.Ioo a b, W.Fee A (X t) M' := by
  obtain ⟨t,ht,_,fee⟩ := h.select ha hb hab (p := fun _ => True) (by simp) le
  exact ⟨_,ht,fee⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
