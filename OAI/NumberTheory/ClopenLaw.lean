/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support

/-!
# Representing masses on clopen tests

A directed gap gives the mass where one test holds and a second fails.
Splitting this gap on a third test gives finite realizations. Compactness
and regularity give a single measure whose support respects all joins.
-/

open MeasureTheory Set Filter

namespace OAI.NumberTheory

variable {Ω ι : Type*}

/-- The proposed mass of the part of test `a` outside test `b`. -/
@[expose] public noncomputable def gapMass (m : ι → ι → ι) (v : ι → ℝ) (a b : ι) : ℝ :=
  v a - v (m a b)

namespace ClopenLaw

/-- An upper bound with the inclusion-exclusion mass is the union a.e. -/
public lemma ae_union [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {A B U : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hU : A ∪ B ⊆ U)
    (mass : μ.real U + μ.real (A ∩ B) = μ.real A + μ.real B) :
    U =ᵐ[μ] (A ∪ B : Set Ω) := by
  have eq := add_right_cancel (mass.trans (measureReal_union_add_inter hB).symm)
  have same : μ U = μ (A ∪ B) := by
    rw [← ofReal_measureReal (μ := μ) (s := U), ← ofReal_measureReal (μ := μ) (s := A ∪ B), eq]
  exact (ae_eq_of_subset_of_measure_ge hU same.le (hA.union hB).nullMeasurableSet
    (measure_ne_top μ _)).symm

variable (E : ι → Set Ω) (m j : ι → ι → ι) (v : ι → ℝ)
  (meet : ∀ i k, E (m i k) = E i ∩ E k)
  (join : ∀ i k, E i ∪ E k ⊆ E (j i k))
  (mono : ∀ ⦃i k⦄, E i ⊆ E k → v i ≤ v k)
  (split : ∀ a b x, gapMass m v (m a x) b + gapMass m v a (j b x) = gapMass m v a b)

include mono in
private lemma mass_eq {i k : ι} (h : E i = E k) : v i = v k :=
  le_antisymm (mono h.subset) (mono h.symm.subset)

include meet mono in
private lemma gap_eq {i k : ι} (h : E i = E k) (b : ι) :
    gapMass m v i b = gapMass m v k b := by
  have eq : E (m i b) = E (m k b) := by
    rw [meet, h, meet]
  rw [gapMass, gapMass, mass_eq E v mono h, mass_eq E v mono eq]

variable [MeasurableSpace Ω]

include meet join mono split in
/-- Record the requested tests and those forced true or false on the cell.
In the two children the splitting test is forced, so it needs no further split. -/
private lemma finite_cell [MeasurableSingletonClass Ω] (s : Finset ι) (a b : ι) :
    ∃ μ : FiniteMeasure Ω, ∀ u, (u ∈ s ∨ E a ⊆ E u ∨ E u ⊆ E b) →
      μ.toMeasure.real (E u) = gapMass m v (m u a) b := by
  classical
  have zero_gap {i k : ι} (h : E i ⊆ E k) : gapMass m v i k = 0 := by
    apply sub_eq_zero.mpr
    apply mass_eq E v mono
    rw [meet, inter_eq_self_of_subset_left h]
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    by_cases h : E a ⊆ E b
    · refine ⟨0, fun u _ => ?_⟩
      have sub : E (m u a) ⊆ E b := by
        rw [meet]
        exact inter_subset_right.trans h
      simp [zero_gap sub]
    obtain ⟨w, hw, hn⟩ := sdiff_nonempty.mpr h
    have nonneg : 0 ≤ gapMass m v a b := by
      apply sub_nonneg.mpr
      apply mono
      rw [meet]
      exact inter_subset_left
    let d : NNReal := ⟨_, nonneg⟩
    refine ⟨⟨d • Measure.dirac w, inferInstance⟩, fun u hu => ?_⟩
    change (d • Measure.dirac w).real (E u) = _
    rcases hu with hu | hu | hu
    · exact (Finset.notMem_empty u hu).elim
    · have eq : E (m u a) = E a := by
        rw [meet, inter_eq_self_of_subset_right hu]
      rw [gap_eq E m v meet mono eq]
      rw [measureReal_nnreal_smul_apply, Measure.real, Measure.dirac_apply_of_mem (hu hw),
        ENNReal.toReal_one, mul_one]
      rfl
    · have sub : E (m u a) ⊆ E b := by
        rw [meet]
        exact inter_subset_left.trans hu
      have out : w ∉ E u := fun hwu => hn (hu hwu)
      rw [zero_gap sub, measureReal_nnreal_smul_apply]
      simp [Measure.real, out]
  | @insert x s _ ih =>
    obtain ⟨μ, hμ⟩ := ih (m a x) b
    obtain ⟨ν, hν⟩ := ih a (j b x)
    refine ⟨μ + ν, fun u hu => ?_⟩
    have left : u ∈ s ∨ E (m a x) ⊆ E u ∨ E u ⊆ E b := by
      rw [meet]
      rcases hu with h | h | h
      · rcases Finset.mem_insert.mp h with rfl | hs
        · exact .inr (.inl inter_subset_right)
        · exact .inl hs
      · exact .inr (.inl (inter_subset_left.trans h))
      · exact .inr (.inr h)
    have right : u ∈ s ∨ E a ⊆ E u ∨ E u ⊆ E (j b x) := by
      rcases hu with h | h | h
      · rcases Finset.mem_insert.mp h with rfl | hs
        · exact .inr (.inr (subset_union_right.trans (join b _)))
        · exact .inl hs
      · exact .inr (.inl h)
      · exact .inr (.inr (h.trans (subset_union_left.trans (join b x))))
    have assoc : E (m u (m a x)) = E (m (m u a) x) := by
      rw [meet, meet, meet, meet, inter_assoc]
    change (μ.toMeasure + ν.toMeasure).real _ = _
    rw [measureReal_add_apply, hμ u left, hν u right, gap_eq E m v meet mono assoc, split]

variable [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]

public lemma continuous_mass {A : Set Ω} (hA : IsClopen A) :
    Continuous (fun μ : FiniteMeasure Ω => μ.toMeasure.real A) := by
  let f : C(Ω, ℝ) := ⟨A.indicator (fun _ => 1), hA.continuous_indicator continuous_const⟩
  apply (FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact f)).congr
  intro μ
  exact integral_indicator_one hA.1.measurableSet

variable [T2Space Ω] (cl : ∀ i, IsClopen (E i)) (t o : ι) (ht : E t = univ)

include meet join mono split cl ht in
private lemma regular_law (ho : v o = 0) (nonneg : ∀ i, 0 ≤ v i) :
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧ μ.Regular ∧ ∀ i, μ.real (E i) = v i := by
  let cap : NNReal := ⟨v t, nonneg t⟩
  have compact := isCompact_setOfPred_finiteMeasure_eq_of_compactSpace Ω cap
  obtain ⟨μ, _, hμ⟩ := compact.inter_iInter_nonempty
    (fun i => {μ | μ.toMeasure.real (E i) = v i})
    (fun i => isClosed_eq (continuous_mass (cl i)) continuous_const) (by
      intro s
      obtain ⟨ν, hν⟩ := finite_cell E m j v meet join mono split s t o
      have mass (i) (hi : i ∈ s ∨ E t ⊆ E i ∨ E i ⊆ E o) :
          ν.toMeasure.real (E i) = v i := by
        have full : E (m i t) = E i := by rw [meet, ht, inter_univ]
        have null : v (m (m i t) o) = 0 := by
          apply le_antisymm _ (nonneg _)
          rw [← ho]
          apply mono
          rw [meet]
          exact inter_subset_right
        rw [hν i hi, gapMass, null, sub_zero, mass_eq E v mono full]
      refine ⟨ν, ?_, mem_iInter₂.mpr fun i hi => mass i (.inl hi)⟩
      apply Subtype.ext
      change ν.toMeasure.real univ = v t
      rw [← ht]
      exact mass t (.inr (.inl Subset.rfl)))
  -- Regularization preserves clopen masses through their continuous indicators.
  obtain ⟨ν, reg, fin, agree⟩ := μ.toMeasure.exists_regular_eq_of_compactSpace
  refine ⟨ν, fin, reg, fun i => ?_⟩
  let f : C(Ω, ℝ) := ⟨(E i).indicator (fun _ => 1), (cl i).continuous_indicator continuous_const⟩
  have eq := agree (BoundedContinuousFunction.mkOfCompact f)
  change (∫ w, (E i).indicator (1 : Ω → ℝ) w ∂μ.toMeasure) =
    ∫ w, (E i).indicator (1 : Ω → ℝ) w ∂ν at eq
  rw [integral_indicator_one (cl i).1.measurableSet,
    integral_indicator_one (cl i).1.measurableSet] at eq
  exact eq.symm.trans (mem_iInter.mp hμ i)

end ClopenLaw

open ClopenLaw in
/-- Exact splitting characterizes regular representations with simultaneous
join agreement. A test of mass zero suffices even if it is nonempty. -/
public theorem clopen_law_iff [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    (E : ι → Set Ω) (m j : ι → ι → ι) (v : ι → ℝ)
    (cl : ∀ i, IsClopen (E i))
    (meet : ∀ i k, E (m i k) = E i ∩ E k)
    (join : ∀ i k, E i ∪ E k ⊆ E (j i k))
    (t o : ι) (ht : E t = univ) (ho : v o = 0) :
    ((∀ i, 0 ≤ v i) ∧ (∀ ⦃i k⦄, E i ⊆ E k → v i ≤ v k) ∧
      ∀ a b x, gapMass m v (m a x) b + gapMass m v a (j b x) = gapMass m v a b) ↔
    ∃ μ : Measure Ω, IsFiniteMeasure μ ∧ μ.Regular ∧ (∀ i, μ.real (E i) = v i) ∧
      ∀ᵐ w ∂μ, ∀ b x, w ∈ E (j b x) ↔ w ∈ E b ∪ E x := by
  constructor
  · rintro ⟨nonneg, mono, split⟩
    obtain ⟨μ, fin, reg, mass⟩ :=
      regular_law E m j v meet join mono split cl t o ht ho nonneg
    refine ⟨μ, fin, reg, mass, ?_⟩
    -- Every exceptional set is open and null, hence misses the same support.
    filter_upwards [Measure.support_mem_ae_of_regular (μ := μ)] with w hw
    intro b x
    have eq : E (j b x) =ᵐ[μ] (E b ∪ E x : Set Ω) := by
      apply ae_union (cl b).1.measurableSet (cl x).1.measurableSet (join b x)
      rw [inter_comm, ← meet, mass, mass, mass, mass]
      have full (i) : E (m t i) = E i := by rw [meet, ht, univ_inter]
      have top (i) := mass_eq E v mono (full i)
      have h := split t b x
      rw [gap_eq E m v meet mono (full x), gapMass, gapMass, gapMass, top, top] at h
      linarith only [h]
    refine ⟨?_, fun h => join b x h⟩
    intro h
    by_contra outside
    have exceptional := (cl (j b x)).2.sdiff ((cl b).1.union (cl x).1)
    exact Measure.subset_compl_support_of_isOpen exceptional (ae_eq_set.mp eq).1 ⟨h, outside⟩ hw
  · rintro ⟨μ, fin, _, mass, joins⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [← mass i]
      exact measureReal_nonneg
    · intro i k h
      rw [← mass, ← mass]
      exact measureReal_mono h
    intro a b x
    have gap (i k) : gapMass m v i k = μ.real (E i \ E k) := by
      rw [gapMass, ← mass, ← mass, meet]
      exact (eq_sub_of_add_eq (measureReal_sdiff_add_inter (cl k).1.measurableSet)).symm
    have eq : E a \ E (j b x) =ᵐ[μ] (E a \ (E b ∪ E x) : Set Ω) := by
      exact ae_eq_set_sdiff .rfl (joins.mono fun _ hw => propext (hw b x))
    rw [gap, gap, gap, meet, inter_sdiff_right_comm, measureReal_congr eq, ← Set.sdiff_sdiff]
    exact measureReal_inter_add_sdiff (cl x).1.measurableSet

end OAI.NumberTheory
