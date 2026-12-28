/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Realization
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Clock recovery

Recover both coordinates from prefix events. Each subbox clock puts
the coordinates in its half-open rectangle almost everywhere. For
`0 < t ≤ c.box.h`, splitting the band at an interior frequency gives
two lower bounds whose sum is the mass below `t`. Both bounds are
therefore exact. This gives the joint Lebesgue law on the box.
Vertical boundaries are then null, so the same containment identifies
every subbox clock up to null sets.
-/

open MeasureTheory Filter Set Topology
namespace OAI.NumberTheory.BSD.RADCOM.Trials

public lemma measurable_rect (B) : MeasurableSet (rect B) :=
  measurableSet_Ioo.prod measurableSet_Ico

public lemma rect_mono {A B} (h : A ≤ B) : rect A ⊆ rect B :=
  prod_mono (Ioo_subset_Ioo h.1.1 h.1.2) (Ico_subset_Ico le_rfl h.2)

public lemma volumeReal_rect (B) : volume.real (rect B) = B.mass := by
  simp [rect, Measure.real, Band.carrier, Box.mass, Band.ell, Measure.volume_eq_prod,
    B.lo_lt_hi.le, B.h_nonneg, mul_comm]

public lemma finite_rect (B) : IsFiniteMeasure (volume.restrict (rect B)) := by
  constructor
  simp [rect, Band.carrier, Measure.volume_eq_prod]
  finiteness

namespace Clock

/-! ## Quantile helper -/

variable {μ : Measure Ω} [IsFiniteMeasure μ]

lemma force {s t : Set Ω} (hs : MeasurableSet s) (sub : s ≤ᵐ[μ] t)
    (h : μ.real t ≤ μ.real s) : s =ᵐ[μ] t :=
  ae_eq_of_ae_subset_of_measure_ge sub
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h)
    hs.nullMeasurableSet (measure_ne_top _ _)

lemma mono {s t : Set Ω} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- Recover coordinate from a nested family of clocks. -/
lemma quantile {a b : ℝ} (hab : a ≤ b) (E : Ioc a b → Set Ω)
    (meas : ∀ t, MeasurableSet (E t))
    (le : ∀ s t, s ≤ t → E s ≤ᵐ[μ] E t)
    {k : ℝ} (mass : ∀ t, μ.real (E t) = ((t : ℝ) - a) * k) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, f ω ∈ Icc a b) ∧
      ∀ t : Ioc a b, (f ⁻¹' Iio t.val) =ᵐ[μ] E t := by
  classical
  -- Work in the complete interval, so an empty family of cuts has infimum b.
  have : Fact (a ≤ b) := ⟨hab⟩
  let Q := {q : ℚ // (q : ℝ) ∈ Ioc a b}
  let v (q : Q) : Ioc a b := ⟨q.val, q.property⟩
  let g (q : Q) (ω : Ω) : Icc a b :=
    if ω ∈ E (v q) then ⟨(v q).val, (v q).property.1.le, (v q).property.2⟩ else ⊤
  let f (ω : Ω) : ℝ := ↑(⨅ q, g q ω)
  have fm : Measurable f := measurable_subtype_coe.comp
    (Measurable.iInf (f := g) fun q => measurable_const.ite (meas (v q)) measurable_const)
  refine ⟨f, fm, fun ω => (⨅ q, g q ω).property, fun t => ?_⟩
  have cut (ω) : f ω < t.val ↔ ∃ q : Q, v q < t ∧ ω ∈ E (v q) := by
    let x : Icc a b := ⟨t, t.property.1.le, t.property.2⟩
    change (⨅ q, g q ω) < x ↔ _
    rw [iInf_lt_iff]
    refine exists_congr fun q => ?_
    unfold g
    split_ifs with hq
    · exact (and_iff_left hq).symm
    · simp [hq]
  refine force (fm measurableSet_Iio) ?_ ?_
  · have h : ∀ᵐ ω ∂μ, ∀ q : Q, v q < t → ω ∈ E (v q) → ω ∈ E t :=
      ae_all_iff.mpr fun q => eventually_imp_distrib_left.mpr fun hq => le _ _ hq.le
    filter_upwards [h] with ω hω hlt
    obtain ⟨q, hq, he⟩ := (cut ω).mp hlt
    exact hω q hq he
  · -- Rational cuts from below have masses tending to the requested mass.
    rw [mass]
    obtain ⟨u, -, hu, lim⟩ := Real.exists_seq_rat_strictMono_tendsto t.val
    refine le_of_tendsto ((lim.sub_const a).mul_const k) ?_
    filter_upwards [lim.eventually (lt_mem_nhds t.property.1)] with n hn
    let q : Q := ⟨u n, hn, (hu n).le.trans t.property.2⟩
    refine (mass (v q)).symm.le.trans (measureReal_mono ?_)
    exact fun ω hw => (cut ω).mpr ⟨q, hu n, hw⟩

/-! ## Prefix rectangles -/

@[expose]
public def pairs : Set (Set (ℝ × ℝ)) := image2 (· ×ˢ ·) (range Iio) (range Iio)

public lemma piSystem : IsPiSystem pairs := isPiSystem_Iio.prod isPiSystem_Iio

public lemma generate : MeasurableSpace.generateFrom pairs = Prod.instMeasurableSpace := by
  have h : IsCountablySpanning (range (Iio (α := ℝ))) :=
    ⟨fun n => Iio n, fun n => mem_range_self _, eq_univ_of_forall (fun x =>
      mem_iUnion.mpr (exists_nat_gt x))⟩
  exact generateFrom_eq_prod (borel_eq_generateFrom_Iio ℝ).symm
    (borel_eq_generateFrom_Iio ℝ).symm h h

noncomputable section

def X (B : Box) (s : Ioc B.lo B.hi) : Box :=
  B.withBand ⟨B.lo, s, s.property.1, (sub_le_sub s.property.2 le_rfl).trans B.small⟩

def Y (B : Box) (t : Ioc 0 B.h) : Box := ⟨B.band, t, t.property.1.le⟩

def frame (B : Box) (s : Ioc B.lo B.hi) (t : Ioc 0 B.h) : Box := ⟨(X B s).band, t, t.property.1.le⟩

lemma X_le (B s) : X B s ≤ B := ⟨⟨le_rfl, s.property.2⟩, le_rfl⟩
lemma Y_le (B t) : Y B t ≤ B := ⟨le_rfl, t.property.2⟩

lemma frame_le (B s t) : frame B s t ≤ B := ⟨(X_le B s).1, t.property.2⟩

def support (B : Box) := Ico B.lo B.hi ×ˢ Ico 0 B.h

lemma rect_support (B) : rect B ⊆ support B := prod_mono Ioo_subset_Ico_self Subset.rfl

lemma clip (B) {E} (h : E ∈ pairs) :
    (E ∩ support B = ∅ ∧ E ∩ rect B = ∅) ∨
    ∃ (s : Ioc B.lo B.hi) (t : Ioc 0 B.h),
      E ∩ support B = support (frame B s t) ∧ E ∩ rect B = rect (frame B s t) := by
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := h
  rcases ((Iio a ×ˢ Iio b) ∩ support B).eq_empty_or_nonempty with empty | ⟨x, ⟨xa, xb⟩, hx, hy⟩
  · exact .inl ⟨empty, eq_empty_of_subset_empty
      ((inter_subset_inter_right _ (rect_support B)).trans empty.subset)⟩
  let s : Ioc B.lo B.hi := ⟨min B.hi a, hx.1.trans_lt (lt_min hx.2 xa), min_le_left ..⟩
  let t : Ioc 0 B.h := ⟨min B.h b, hy.1.trans_lt (lt_min hy.2 xb), min_le_left ..⟩
  refine .inr ⟨s, t, ?_, ?_⟩
  · rw [inter_comm, support, prod_inter_prod, Ico_inter_Iio, Ico_inter_Iio]
    rfl
  · rw [rect, Band.carrier, prod_inter_prod, Iio_inter_Ioo, min_comm a,
      inter_comm (Iio b), Ico_inter_Iio]
    rfl

public lemma clip_rect (B : Box) {E} (h : E ∈ pairs) :
    E ∩ rect B = ∅ ∨ ∃ A ≤ B, E ∩ rect B = rect A := by
  rcases clip B h with ⟨_, e⟩ | ⟨s, t, _, e⟩
  · exact .inl e
  · exact .inr ⟨_, frame_le B s t, e⟩

/-! ## Joint law -/

variable {C : Sheet} [C.Length] {c : Cell C} (h : c.Realization μ)
variable
  {f : Ω → ℝ × ℝ} (fm : Measurable f)
  (bounds : ∀ ω, f ω ∈ Icc c.box.lo c.box.hi ×ˢ Icc 0 c.box.h)
  (fx : ∀ s : Ioc c.box.lo c.box.hi, {ω | (f ω).1 < s} =ᵐ[μ] event (clock (X c.box s)))
  (fy : ∀ t : Ioc 0 c.box.h, {ω | (f ω).2 < t} =ᵐ[μ] event (clock (Y c.box t)))

include h bounds fx fy

/-- Each subbox clock forces both coordinates into the half-open rectangle
almost everywhere. We can drop the left endpoint once we know the joint law. -/
lemma clock_subset {A} (ha : A ≤ c.box) :
    event (clock A) ≤ᵐ[μ] f ⁻¹' support A := by
  rcases A.h_nonneg.eq_or_lt with z|a
  · have e : event (clock A) =ᵐ[μ] (∅ : Set Ω) := by
      rw [ae_eq_empty, ← measureReal_eq_zero_iff, h.clock_measure ha, Box.mass, ← z, zero_mul]
    exact e.le.trans (Eventually.of_forall (fun _ => False.elim))
  have lower : ∀ᵐ ω ∂μ, ω ∈ event (clock A) → A.lo ≤ (f ω).1 := by
    rcases ha.1.1.eq_or_lt with e|l
    · exact .of_forall fun ω _ => e.ge.trans (bounds ω).1.1
    let r : Ioc c.box.lo c.box.hi := ⟨A.lo, l, A.lo_lt_hi.le.trans ha.1.2⟩
    filter_upwards [fx r, h.clock_excludes ha (X_le _ r) (.inr le_rfl)]
      with _ x y a using le_of_not_gt (fun b => y a (x.mp b))
  let s : Ioc c.box.lo c.box.hi := ⟨A.hi, ha.1.1.trans_lt A.lo_lt_hi, ha.1.2⟩
  let t : Ioc 0 c.box.h := ⟨A.h, a, ha.2⟩
  have x : A ≤ X c.box s := ⟨⟨ha.1.1, le_rfl⟩, ha.2⟩
  have y : A ≤ Y c.box t := ⟨ha.1, le_rfl⟩
  filter_upwards [lower, fx s, fy t, h.clock_mono x (X_le ..), h.clock_mono y (Y_le ..)]
    with ω l e g u v b using ⟨⟨l b, e.mpr (u b)⟩, (bounds ω).2.1, g.mpr (v b)⟩

omit bounds fx
variable (subbox : ∀ {A}, A ≤ c.box → event (clock A) ≤ᵐ[μ] f ⁻¹' support A)
include fm subbox

lemma prefix_mass (s t) :
    μ.real (f ⁻¹' support (frame c.box s t)) = (frame c.box s t).mass := by
  let L := f ⁻¹' support (frame c.box s t)
  let H := {ω | (f ω).2 < t.val}
  have sub : L ⊆ H := fun _ hx => hx.2.2
  have mass : μ.real H = t.val * (c.box.hi - c.box.lo) :=
    (measureReal_congr (fy t)).trans (h.clock_measure (Y_le c.box t))
  have lower {A} (ha : A ≤ c.box) : A.mass ≤ μ.real (f ⁻¹' support A) := by
    rw [← h.clock_measure ha]
    exact mono (subbox ha)
  refine le_antisymm ?_ (lower (frame_le c.box s t))
  change μ.real L ≤ t.val * (s.val - c.box.lo)
  rcases s.property.2.eq_or_lt with e | lt
  · rw [e, ← mass]
    exact measureReal_mono sub
  -- The complementary frame accounts for all remaining mass below t.
  let I : Band := ⟨s, c.box.hi, lt, (sub_le_sub le_rfl s.property.1.le).trans c.box.small⟩
  let R := (Y c.box t).withBand I
  have hr : R ≤ c.box := ⟨⟨s.property.1.le, le_rfl⟩, t.property.2⟩
  have right : f ⁻¹' support R ⊆ H \ L :=
    fun _ hx => ⟨hx.2.2, fun hl => hx.1.1.not_gt hl.1.2⟩
  have bound := (lower hr).trans (measureReal_mono right)
  have ml : MeasurableSet L := fm (measurableSet_Ico.prod measurableSet_Ico)
  rw [measureReal_sdiff sub ml, mass] at bound
  change t.val * (c.box.hi - s.val) ≤ _ at bound
  linarith only [bound]

lemma joint : MeasurePreserving f μ (volume.restrict (rect c.box)) := by
  have := finite_rect c.box
  -- The full clock has total mass, so its containment gives the joint support.
  have full : event (clock c.box) =ᵐ[μ] (univ : Set Ω) :=
    force (measurableSet_event _) (subset_univ _).eventuallySubset
      (h.total.trans (h.clock_measure le_rfl).symm).le
  have fs : ∀ᵐ ω ∂μ, f ω ∈ support c.box :=
    (full.symm.le.trans (subbox le_rfl)).mono fun _ hω => hω trivial
  refine ⟨fm, ext_of_generate_finite pairs generate.symm piSystem ?_ ?_⟩
  · intro E hE
    have m : MeasurableSet E := generate ▸ MeasurableSpace.measurableSet_generateFrom hE
    have restrict : f ⁻¹' E =ᵐ[μ] f ⁻¹' (E ∩ support c.box) :=
      fs.mono fun _ hx => propext (and_iff_left hx).symm
    rw [← measureReal_eq_measureReal_iff, map_measureReal_apply fm m,
      measureReal_restrict_apply m, measureReal_congr restrict]
    rcases clip c.box hE with ⟨a, b⟩ | ⟨s, t, a, b⟩
    · rw [a, b, preimage_empty, measureReal_empty, measureReal_empty]
    · rw [a, b, volumeReal_rect]
      exact prefix_mass h fm fy subbox s t
  · rw [← measureReal_eq_measureReal_iff, measureReal_restrict_apply_univ,
      map_measureReal_apply fm .univ, preimage_univ]
    exact h.total.trans (volumeReal_rect _).symm

omit h fm fy subbox [IsFiniteMeasure μ] in
public lemma vertical_null {B : Box} (p : MeasurePreserving f μ (volume.restrict (rect B))) (x : ℝ) :
    ∀ᵐ ω ∂μ, (f ω).1 ≠ x := by
  refine p.quasiMeasurePreserving.ae (p := fun z => z.1 ≠ x) ?_
  refine ae_restrict_of_ae ?_
  have e : {z : ℝ × ℝ | ¬ z.1 ≠ x} = {x} ×ˢ univ := by ext; simp
  rw [ae_iff, e]
  simp [Measure.volume_eq_prod]

omit fm fy in
lemma frame_event (p : MeasurePreserving f μ (volume.restrict (rect c.box))) {A} (ha : A ≤ c.box) :
    (f ⁻¹' rect A) =ᵐ[μ] event (clock A) := by
  symm
  refine force (measurableSet_event _) ?_ ?_
  · filter_upwards [subbox ha, vertical_null p A.lo] with ω sub ne hw
    obtain ⟨⟨lo, hi⟩, age⟩ := sub hw
    exact ⟨⟨lo.lt_of_ne ne.symm, hi⟩, age⟩
  · rw [p.measureReal_preimage (measurable_rect _).nullMeasurableSet, h.clock_measure ha,
      measureReal_restrict_apply (measurable_rect _), inter_eq_left.mpr (rect_mono ha),
      volumeReal_rect]

end
end Clock

namespace Cell
open Clock

variable {C : Sheet} [C.Length] {c : Cell C}

public lemma Good.exists_stage (hc : c.Good) : ∃ m, c.StageLaws m := by
  obtain ⟨μ, fin, realize⟩ := hc.exists_realization
  have h : c.Realization μ := ⟨hc, fin, realize⟩
  obtain ⟨f, fm, fc, fx⟩ := quantile c.box.lo_lt_hi.le (fun s => event (clock (X c.box s)))
    (fun _ => measurableSet_event _) (fun _ _ le => h.clock_mono ⟨⟨le_rfl,le⟩,le_rfl⟩ (X_le ..))
    (k := c.box.h) (fun s => (h.clock_measure (X_le _ s)).trans (mul_comm ..))
  obtain ⟨g, gm, gc, gy⟩ := quantile c.box.h_nonneg (fun t => event (clock (Y c.box t)))
    (fun _ => measurableSet_event _) (fun _ _ le => h.clock_mono ⟨le_rfl,le⟩ (Y_le ..))
    (k := c.box.ell) (fun t => by
      rw [sub_zero]
      exact h.clock_measure (Y_le ..))
  let coord ω := (f ω, g ω)
  have bounds ω : coord ω ∈ Icc c.box.lo c.box.hi ×ˢ Icc 0 c.box.h := ⟨fc ω, gc ω⟩
  have subbox {A} (ha : A ≤ c.box) : event (clock A) ≤ᵐ[μ] coord ⁻¹' support A :=
    clock_subset h bounds fx gy ha
  have law := joint h (fm.prodMk gm) gy subbox
  exact ⟨⟨μ, coord⟩, fin, realize, law, bounds, fun ha => frame_event h subbox law ha⟩

end Cell
end OAI.NumberTheory.BSD.RADCOM.Trials
