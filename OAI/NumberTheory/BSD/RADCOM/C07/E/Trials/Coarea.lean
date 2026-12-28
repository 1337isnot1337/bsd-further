/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Reach
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Coarea bound for a submodular cost

For a nonnegative observable, define the area (up to an arbitrary
truncation) by integrating the cost of the positive superlevel
events. Assume the event cost nonnegative, submodular and lower
semicontinuous on the reachable events with the measure topology.

Adding an event indicator increases area by at most its cost. This
follows by integrating a submodular inequality against the event
intersected with the old superlevel with shifted threshold, with the
boundary term at zero accounting for the cost.

More generally an observable is *affordable* with budget K if adding
it increases area by at most K. Develop this calculus to obtain
low-cost superlevels of limits.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Trials.Decode

open Filter Set MeasureTheory
open scoped ENNReal Topology

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Event cost. -/
structure Cost (s : Set (MeasuredSets μ)) (c : Set α → ℝ≥0∞) : Prop extends Seeds s where
  nil : c ∅ = 0
  submod {A B} : Reach s A → Reach s B → c (A ∪ B) + c (A ∩ B) ≤ c A + c B
  lsc {A : ℕ → Set α} {X}
    : (∀ n, Reach s (A n)) → Reach s X → (∀ᵐ a ∂μ, ∀ᶠ n in atTop, a ∈ A n ↔ a ∈ X)
      → c X ≤ liminf (fun n => c (A n)) atTop

def lev (f : α → ℝ) (t : ℝ) := {a | t < f a}

def area (c : Set α → ℝ≥0∞) (T : ℝ) (f : α → ℝ) := ∫⁻ t in Ico 0 T, c (lev f t)

structure Affordable (s : Set (MeasuredSets μ)) (c : Set α → ℝ≥0∞) (Y : α → ℝ) (K : ℝ) : Prop where
  budget : 0 ≤ K
  nonneg (a) : 0 ≤ Y a
  seen : Seen s Y
  add {X} : Seen s X → (∀ a, 0 ≤ X a) → ∀ T, area c T (fun a => X a + Y a) ≤ area c T X + .ofReal K

variable {s : Set (MeasuredSets μ)} {c : Set α → ℝ≥0∞} {X Y : α → ℝ} {A : Set α} {K L : ℝ}

lemma Seen.meas (h : Seen s X) : Measurable X :=
  measurable_of_Ioi fun t => (h t).meas

private lemma ae_level {F : ℕ → α → ℝ} (h : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (X a)))
    {v : ℕ → ℝ} {t} (l : Tendsto v atTop (𝓝 t)) (ne : ¬0 < μ {a | X a = t}) :
    ∀ᵐ a ∂μ, ∀ᶠ n in atTop, a ∈ lev (F n) (v n) ↔ a ∈ lev X t := by
  have : ∀ᵐ a ∂μ, X a ≠ t := by simpa [ae_iff] using ne
  filter_upwards [h,this] with a ha hne
  rcases hne.lt_or_gt with h|h
  · exact (ha.eventually_lt l h).mono fun _ e => iff_of_false e.not_gt h.not_gt
  · exact (l.eventually_lt ha h).mono fun _ e => iff_of_true e h

namespace Cost

variable [IsFiniteMeasure μ] (h : Cost s c)
include h

private lemma meas_inter (hx : Seen s X) (ha : Reach s A) :
    Measurable (fun t => c (A ∩ lev X t)) := by
  have hs := Measure.countable_meas_level_set_pos (μ := μ) hx.meas
  refine measurable_of_restrict_of_restrict_compl hs.measurableSet ?_ ?_
  · have := hs.to_subtype
    exact measurable_of_countable _
  apply LowerSemicontinuous.measurable
  refine lowerSemicontinuous_iff_isClosed_preimage.mpr fun y => isSeqClosed_iff_isClosed.mp ?_
  intro u t hy l
  apply le_trans (h.lsc (A := fun n => A ∩ lev X (u n)) (fun _ => h.inter ha (hx _))
    (h.inter ha (hx t)) ?_)
  · exact liminf_le_of_frequently_le (Frequently.of_forall hy)
  · filter_upwards [ae_level (F := fun _ => X) (.of_forall fun _ => tendsto_const_nhds)
      (tendsto_subtype_rng.mp l) t.2] with _ ha
    exact ha.mono fun _ e => and_congr_right' e

lemma meas (hx : Seen s X) : Measurable (fun t => c (lev X t)) := by
  simpa using h.meas_inter hx h.all

lemma fatou {F : ℕ → α → ℝ} (hf : ∀ n, Seen s (F n)) (hx : Seen s X)
    (l : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (X a))) (T) :
    area c T X ≤ liminf (fun n => area c T (F n)) atTop := by
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le fun n => h.meas (hf n))
  apply ae_restrict_of_ae
  have : ∀ᵐ t ∂volume, ¬0 < μ {a | X a = t} := by
    rw [ae_iff]; simp only [not_not]
    exact (Measure.countable_meas_level_set_pos hx.meas).measure_zero volume
  exact this.mono fun t ht => h.lsc (fun n => hf n t) (hx t) (ae_level l tendsto_const_nhds ht)

lemma limit {F : ℕ → α → ℝ} (hf : ∀ n, Affordable s c (F n) K)
    (hx : Measurable X) (pos : ∀ a, 0 ≤ X a)
    (l : ∀ᵐ a ∂μ, Tendsto (fun n => F n a) atTop (𝓝 (X a))) :
    Affordable s c X K := by
  have sx := h.seen_limit (fun n => (hf n).seen) hx l
  refine ⟨(hf 0).budget,pos,sx,fun hy nn T => ?_⟩
  exact (h.fatou (fun n => h.seen_add hy (hf n).seen) (h.seen_add hy sx)
    (l.mono fun _ ha => ha.const_add _) T).trans
      (liminf_le_of_frequently_le (.of_forall fun n => (hf n).add hy nn T))

lemma zero : Affordable s c (fun _ => 0) 0 :=
  ⟨le_rfl,fun _ => le_rfl,h.seen_const _,by simp⟩

lemma plus (hx : Affordable s c X K) (hy : Affordable s c Y L) :
    Affordable s c (fun a => X a + Y a) (K + L) := by
  refine ⟨add_nonneg hx.budget hy.budget,fun _ => add_nonneg (hx.nonneg _) (hy.nonneg _),
    h.seen_add hx.seen hy.seen, fun hz nn T => ?_⟩
  rw [ENNReal.ofReal_add hx.budget hy.budget]
  simp_rw [← add_assoc]
  exact (hy.add (h.seen_add hz hx.seen) (fun _ => add_nonneg (nn _) (hx.nonneg _)) T).trans
    (add_le_add_left (hx.add hz nn T) _)

lemma sum {ι : Type*} (t : Finset ι) {F : ι → α → ℝ} (hf : ∀ i, Affordable s c (F i) K) :
    Affordable s c (fun a => ∑ i ∈ t, F i a) (t.card * K) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h.zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [add_comm _ 1, add_mul, one_mul]
    exact h.plus (hf i) ih

variable {r : ℝ}

omit h in
private lemma shift {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hb : ∀ t, t < 0 → f t ≤ .ofReal K)
    (hr : 0 ≤ r) (T : ℝ) :
    ∫⁻ t in Ico 0 T, f (t-r) ≤ ENNReal.ofReal (r * K) + ∫⁻ t in Ico 0 T, f t := by
  have sub : Ico 0 T ⊆ (· - r) ⁻¹' (Ico (-r) 0 ∪ Ico 0 T) := by
    intro t ht
    rcases lt_or_ge (t-r) 0 with hn|hn
    · exact .inl ⟨by linarith [ht.1],hn⟩
    · exact .inr ⟨hn,(sub_le_self _ hr).trans_lt ht.2⟩
  apply (lintegral_mono_set sub).trans
  rw [(measurePreserving_sub_right ..).setLIntegral_comp_preimage
    (measurableSet_Ico.union measurableSet_Ico) hf]
  apply (lintegral_union_le ..).trans
  apply add_le_add_left
  rw [ENNReal.ofReal_mul hr, mul_comm,
    show ENNReal.ofReal r = volume (Ico (-r) 0) by simp,
    ← setLIntegral_const]
  exact setLIntegral_mono' measurableSet_Ico fun _ ht => hb _ ht.2

omit [IsFiniteMeasure μ] in
lemma inter_le {B} (ha : Reach s A) (hb : Reach s B) :
    c (A ∩ B) ≤ c A + c B :=
  le_trans le_add_self (h.submod ha hb)

lemma indicator (ha : Reach s A) (hk : 0 ≤ K) (hb : c A ≤ .ofReal K) (hr : 0 ≤ r) :
    Affordable s c (A.indicator (fun _ => r)) (r*K) := by
  classical
  refine ⟨mul_nonneg hr hk, indicator_nonneg (fun _ _ => hr), ?_, ?_⟩
  · convert h.seen_mul (h.seen_indicator ha) hr using 1
    funext a; by_cases h : a ∈ A <;> simp [h]
  intro X hx pos T
  by_cases ht : area c T X = ∞
  · simp [ht]
  have finite : ∫⁻ t in Ico 0 T, c (A ∩ lev X t) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun t => h.inter_le ha (hx t)) ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (hb.trans_lt ENNReal.ofReal_lt_top)
      (by simp), lt_top_iff_ne_top.mpr ht⟩
  apply (ENNReal.add_le_add_iff_right finite.ne).mp
  rw [add_assoc]
  refine le_trans ?_ (add_le_add_right (shift (h.meas_inter hx ha) ?_ hr T) (area c T X))
  · rw [area, area, ← lintegral_add_right _ (h.meas_inter hx ha), ← lintegral_add_left (h.meas hx)]
    refine lintegral_mono fun t => ?_
    convert h.submod (hx t) (h.inter ha (hx (t-r))) using 3 <;>
      ext a <;> simp [lev, Set.indicator] <;> grind only
  · intro t hn
    rw [show lev X t = univ from eq_univ_of_forall (fun a => hn.trans_le (pos a)), inter_univ]
    exact hb

lemma weighted (hx : Seen s X) (hx' : ∀ a, X a ∈ Icc 0 1)
    (hk : 0 ≤ K) (hb : ∀ t, c (lev X t) ≤ .ofReal K)
    (ha : Reach s A) (hl : 0 ≤ L) (hb' : c A ≤ .ofReal L) (hr : 0 ≤ r) :
    Affordable s c (fun a => r * (X a * A.indicator (fun _ => 1) a)) (r * (K + L)) := by
  classical
  let F (n : ℕ) (a : α) := ∑ i ∈ Finset.range (n+1),
    (lev X (i / ((n+1 : ℕ) : ℝ)) ∩ A).indicator (fun _ => r / ((n+1 : ℕ) : ℝ)) a
  refine h.limit (F := F) (fun n => ?_)
    (measurable_const.mul (hx.meas.mul (measurable_const.indicator ha.meas)))
    (fun a => mul_nonneg hr (mul_nonneg (hx' a).1 (indicator_nonneg (fun _ _ => zero_le_one) a)))
    (.of_forall fun a => ?_)
  · have budget : r * (K + L) = (Finset.range (n+1)).card * (r / ((n+1 : ℕ) : ℝ) * (K + L)) := by
      rw [Finset.card_range]
      field_simp
    rw [budget]
    refine h.sum _ fun i => h.indicator (h.inter (hx _) ha) (add_nonneg hk hl) ?_ (by positivity)
    rw [ENNReal.ofReal_add hk hl]
    exact (h.inter_le (hx _) ha).trans (add_le_add (hb _) hb')
  · by_cases ha' : a ∈ A
    · rw [indicator_of_mem ha', mul_one]
      refine (((tendsto_nat_ceil_mul_div_atTop (hx' a).1).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul r).congr fun n => ?_
      -- Exactly the first ⌈X a * (n+1)⌉ thresholds contribute.
      have p : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
      have hc : ⌈X a * (n+1 : ℕ)⌉₊ ≤ n+1 :=
        Nat.ceil_le.mpr (mul_le_of_le_one_left p.le (hx' a).2)
      have e : {i ∈ Finset.range (n+1) | i < ⌈X a * (n+1 : ℕ)⌉₊} =
          Finset.range ⌈X a * (n+1 : ℕ)⌉₊ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      simp only [Function.comp_apply, F, Set.indicator, mem_inter_iff, ha', and_true, lev,
        mem_ofPred_eq, div_lt_iff₀ p, ← Nat.lt_ceil]
      rw [← Finset.sum_filter, e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    · simp [F, Set.indicator, ha']

lemma area_le (hx : Affordable s c X K) (T) :
    area c T X ≤ .ofReal K := by
  have e : area c T (fun _ => 0) = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← lintegral_zero (μ := volume.restrict (Ico 0 T))]
    refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
    simp [lev,ht.1.not_gt,h.nil]
  simpa only [e, zero_add] using hx.add (h.seen_const 0) (fun _ => le_rfl) T

lemma cheap (hx : Affordable s c X K) {a b : ℝ} (ha : 0 ≤ a)
    (hl : 0 ≤ L) (gap : K < L * (b-a)) :
    ∃ t ∈ Ico a b, c (lev X t) ≤ .ofReal L := by
  by_contra! he
  have : ENNReal.ofReal (L * (b-a)) ≤ ENNReal.ofReal K := by
    rw [ENNReal.ofReal_mul hl, ← Real.volume_Ico, ← setLIntegral_const]
    apply le_trans (setLIntegral_mono' measurableSet_Ico (fun t ht => (he t ht).le))
    exact (lintegral_mono_set (Ico_subset_Ico ha le_rfl)).trans (h.area_le hx b)
  exact gap.not_ge ((ENNReal.ofReal_le_ofReal_iff hx.budget).mp this)

end Cost
end
end OAI.NumberTheory.BSD.RADCOM.Trials.Decode
