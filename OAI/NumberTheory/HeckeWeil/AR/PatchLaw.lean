/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Scores
public import OAI.NumberTheory.ClopenLaw

/-!
# Stone model for scores

A maximal flat in flag geometry uses a distributive patch D of the
rank lattice L. Its length valuation gives a finite measure on a
compactum of truth assignments (filters), compatible (mod null) with
lattice expressions in D.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Stone

/-- Filters in L; allowing improper. -/
def World (L : Type*) [RankLat L] := {f : L → Bool // f ⊤ = true ∧ ∀ x y, f (x ⊓ y) = (f x && f y)}

variable {L : Type*} [RankLat L]

instance : TopologicalSpace (World L) := inferInstanceAs (TopologicalSpace (Subtype _))

instance : CompactSpace (World L) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  apply IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const)
  change IsClosed {f : L → Bool | ∀ x y, f (x ⊓ y) = (f x && f y)}
  simp only [ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (continuous_apply _) ?_
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 && p.2)).comp
    (((continuous_apply x) : Continuous (fun f : L → Bool => f x)).prodMk (continuous_apply y))

instance : T2Space (World L) := inferInstanceAs (T2Space (Subtype _))

instance : MeasurableSpace (World L) := borel _
instance : BorelSpace (World L) := ⟨rfl⟩

def holds (x : L) : Set (World L) := {f | f.1 x = true}

lemma clopen (x : L) : IsClopen (holds x) :=
  (isClopen_discrete (s := {true})).preimage
    ((continuous_apply x).comp continuous_subtype_val)

lemma meas (x : L) : MeasurableSet (holds x) := (clopen x).1.measurableSet

lemma holds_top : holds (⊤ : L) = univ :=
  eq_univ_of_forall fun f => f.2.1

lemma holds_inf (x y : L) : holds (x ⊓ y) = holds x ∩ holds y := by
  ext f
  simp [holds, f.2.2]

lemma mono_holds : Monotone (holds (L := L)) := fun x y h =>
  calc
    holds x = holds x ∩ holds y := by rw [← holds_inf, inf_eq_left.mpr h]
    _ ⊆ holds y := inter_subset_right

variable {D : Set L}

lemma split (d : Patch D) {a b x : L} (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) :
    gap (a ⊓ x) b + gap a (b ⊔ x) = gap a b := by
  rw [gap_eq, gap_eq, gap_eq, d.distrib ha hb hx]
  have e := len_val (a ⊓ b) (a ⊓ x)
  rw [inf_comm (a ⊓ b), ← inf_assoc, inf_eq_left.mpr inf_le_left] at e
  linarith

lemma continuous_mass (x : L) :
    Continuous (fun μ : FiniteMeasure (World L) => μ.toMeasure.real (holds x)) :=
  ClopenLaw.continuous_mass (clopen x)

/-- A principal filter witnesses every failure of inclusion. -/
lemma le_of_holds_subset {a b : L} (h : holds a ⊆ holds b) : a ≤ b := by
  classical
  let f : World L := ⟨fun x => decide (a ≤ x), by simp, by simp⟩
  have ha : f ∈ holds a := decide_eq_true le_rfl
  exact of_decide_eq_true (h ha)

/-- A distributive patch satisfies the directed gap law on its own indices. -/
lemma law (d : Patch D) :
    ∃ μ : FiniteMeasure (World L), ∀ x ∈ D, μ.toMeasure.real (holds x) = len x := by
  let m (x y : D) : D := ⟨x.val ⊓ y.val, d.inf_mem x.property y.property⟩
  let j (x y : D) : D := ⟨x.val ⊔ y.val, d.sup_mem x.property y.property⟩
  have rep := clopen_law_iff (fun x : D => holds x.val) m j (fun x => len x.val)
    (fun x => clopen x.val) (fun x y => holds_inf x.val y.val)
    (fun x y => union_subset (mono_holds le_sup_left) (mono_holds le_sup_right))
    ⟨⊤, d.top_mem⟩ ⟨⊥, d.bot_mem⟩ holds_top len_bot
  obtain ⟨μ, fin, _, mass, _⟩ := rep.mp
    ⟨fun x => len_nonneg x.val, fun _ _ h => len_mono (le_of_holds_subset h),
      fun a b x => split d a.property b.property x.property⟩
  exact ⟨⟨μ, fin⟩, fun x hx => mass ⟨x, hx⟩⟩

/-- On a bounded sublattice, representing lengths forces distributivity.
The two sides have equal mass, and strict length separates comparable elements. -/
theorem patch_iff_law (bot : ⊥ ∈ D) (top : ⊤ ∈ D)
    (inf_mem : ∀ {x y}, x ∈ D → y ∈ D → x ⊓ y ∈ D)
    (sup_mem : ∀ {x y}, x ∈ D → y ∈ D → x ⊔ y ∈ D) :
    Patch D ↔ ∃ μ : FiniteMeasure (World L), ∀ x ∈ D, μ.toMeasure.real (holds x) = len x := by
  refine ⟨law, ?_⟩
  rintro ⟨μ, mass⟩
  have joins {x y} (hx : x ∈ D) (hy : y ∈ D) :
      holds (x ⊔ y) =ᵐ[μ.toMeasure] (holds x ∪ holds y : Set _) := by
    apply ClopenLaw.ae_union (meas x) (meas y)
      (union_subset (mono_holds le_sup_left) (mono_holds le_sup_right))
    rw [← holds_inf, mass _ (sup_mem hx hy), mass _ (inf_mem hx hy), mass _ hx, mass _ hy,
      add_comm, len_val]
  refine ⟨bot, top, inf_mem, sup_mem, ?_⟩
  intro x y z hx hy hz
  symm
  apply eq_of_len_eq le_inf_sup
  rw [← mass _ (sup_mem (inf_mem hx hy) (inf_mem hx hz)), ← mass _ (inf_mem hx (sup_mem hy hz))]
  apply measureReal_congr
  apply (joins (inf_mem hx hy) (inf_mem hx hz)).trans
  rw [holds_inf, holds_inf, holds_inf, ← inter_union_distrib_left]
  exact ae_eq_set_inter .rfl (joins hy hz).symm

/-- Restriction to the cell realizes all coordinates, including the requested list. -/
lemma finite_law (d : Patch D) (s : Finset D) {a b : L} (ha : a ∈ D) (hb : b ∈ D) :
    ∃ μ : FiniteMeasure (World L), ∀ u : D, (u ∈ s ∨ a ≤ u.val ∨ u.val ≤ b) →
      μ.toMeasure.real (holds u.val) = gap (u.val ⊓ a) b := by
  obtain ⟨μ, mass⟩ := law d
  refine ⟨⟨μ.toMeasure.restrict (holds a \ holds b), inferInstance⟩, fun u _ => ?_⟩
  change (μ.toMeasure.restrict _).real _ = _
  rw [measureReal_restrict_apply (meas u.val), ← inter_sdiff_assoc, ← holds_inf, gap_eq,
    ← mass _ (d.inf_mem u.property ha), ← mass _ (d.inf_mem (d.inf_mem u.property ha) hb),
    holds_inf (u.val ⊓ a) b]
  exact eq_sub_of_add_eq (measureReal_sdiff_add_inter (meas b))

/-- A representing measure on the compactum (at scale c). -/
structure Model (D : Set L) (μ : Measure (World L)) (c : ℝ) : Prop extends Patch D where
  nonneg : 0 ≤ c
  finite : IsFiniteMeasure μ
  seen {x} : x ∈ D → μ.real (holds x) = c * len x

lemma model (d : Patch D) {c : ℝ} (hc : 0 ≤ c) : ∃ μ, Model D μ c := by
  obtain ⟨μ, h⟩ := law d
  exact ⟨c.toNNReal • μ.toMeasure, d, hc, by infer_instance,
    fun hx => by simp [measureReal_nnreal_smul_apply, h _ hx, hc]⟩

variable {μ : Measure (World L)} {c : ℝ} (h : Model D μ c)
include h

lemma Model.ae_bot : ∀ᵐ w ∂μ, w ∉ holds ⊥ := by
  have := h.finite
  have g := h.seen h.bot_mem
  simp [ae_iff] at g ⊢
  simpa using congrArg ENNReal.ofReal g

lemma Model.ae_sup {x y : L} (hx : x ∈ D) (hy : y ∈ D) :
    holds (x ⊔ y) =ᵐ[μ] (holds x ∪ holds y : Set _) := by
  have := h.finite
  apply ClopenLaw.ae_union (meas x) (meas y)
    (union_subset (mono_holds le_sup_left) (mono_holds le_sup_right))
  rw [← holds_inf, h.seen (h.sup_mem hx hy), h.seen (h.inf_mem hx hy), h.seen hx, h.seen hy,
    add_comm, ← mul_add, len_val, mul_add]

end OAI.NumberTheory.HeckeWeil.AR.Stone
