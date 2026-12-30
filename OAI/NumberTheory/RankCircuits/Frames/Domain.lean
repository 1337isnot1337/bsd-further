/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Frames.Ambient
public import Mathlib.Topology.Algebra.Group.Units
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# A fundamental domain with q-good bases
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix MeasureTheory Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius Borel

def dual (g : GL n ℝ) := star g⁻¹

theorem dual_mul (g k : GL n ℝ) : dual (g * k) = dual g * dual k := by simp [dual]
@[simp]
theorem dual_dual (g : GL n ℝ) : dual (dual g) = g := by simp [dual]
@[simp]
theorem abdet_dual (g : GL n ℝ) : abdet (dual g) = (abdet g)⁻¹ := by simp [dual]

def thick (g : GL n ℝ) := minSq (gram g)

theorem measurable_dual : Measurable (dual (n := n)) := continuous_id.inv.star.measurable

theorem measurable_thick : Measurable (thick (n := n)) := by
  unfold thick minSq
  apply Measurable.iInf
  intro x
  simp_rw [eval_gram]
  apply Continuous.measurable
  fun_prop

variable [Nonempty n]

theorem thick_zg (g : GL n ℝ) (γ : GL n ℤ) : thick (g * zg γ) = thick g := by
  simp [thick, ← pull_gram]

theorem thick_dual_zg (g : GL n ℝ) (γ : GL n ℤ) : thick (dual (g * zg γ)) = thick (dual g) := by
  rw [dual_mul, show dual (zg γ) = zg (star γ⁻¹) from by rw [dual, zg_star, map_inv], thick_zg]

def eligible : Set (GL n ℝ) :=
  {g | thick (dual g) * ‖g.val‖^2 ≤ basisFactor (Fintype.card n) ∧
       thick g * ‖g⁻¹.val‖^2 ≤ basisFactor (Fintype.card n)}

theorem exists_eligible (g : GL n ℝ) : ∃ γ, g * zg γ ∈ eligible := by
  obtain ⟨γ, h⟩ := basis g
  refine ⟨γ, ?_⟩
  simpa only [eligible, Set.mem_ofPred_eq, thick_zg, thick_dual_zg]

section
omit [Nonempty n]

theorem measurable_eligible : MeasurableSet (eligible (n := n)) := by
  have nm := openEmbedding_val (n := n) |>.continuous.norm.measurable
  exact (measurableSet_le ((measurable_thick.comp measurable_dual).mul (nm.pow_const 2))
      measurable_const).inter
    (measurableSet_le (measurable_thick.mul ((nm.comp measurable_inv).pow_const 2))
      measurable_const)

def Separated (s : Set (GL n ℝ)) : Prop := ∀ g ∈ s, ∀ γ, g * zg γ ∈ s → γ = 1

end

/-- The dual minimum is constant on the orbit, so eligibility bounds the
norm of the integral change of basis for a fixed frame. -/
private theorem finite_eligible (g : GL n ℝ) : {γ | g * zg γ ∈ eligible}.Finite := by
  let R := √(basisFactor (Fintype.card n) / thick (dual g))
  have bound {γ} (h : g * zg γ ∈ eligible) : ‖(g * zg γ).val‖ ≤ R := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (show 0 < thick (dual g) from minSq_pos _), mul_comm, ← thick_dual_zg g γ]
    exact h.1
  have compact := isCompact_closedBall (0 : Matrix n n ℝ) (‖g⁻¹.val‖ * R)
  have fin := (closedEmbedding_zm.isCompact_preimage compact).finite_of_discrete
  refine (fin.preimage Units.val_injective.injOn).subset ?_
  intro γ hγ
  change zm γ.val ∈ Metric.closedBall (0 : Matrix n n ℝ) _
  rw [Metric.mem_closedBall, dist_zero_right, ← val_zg]
  calc
    _ = ‖g⁻¹.val * (g * zg γ).val‖ := by rw [← Units.val_mul, inv_mul_cancel_left]
    _ ≤ _ := (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (bound hγ) (norm_nonneg _))

structure IsRegion (s : Set (GL n ℝ)) : Prop where
  measurable : MeasurableSet s
  sub : s ⊆ eligible
  sep : Separated s
  cover (g : GL n ℝ) : ∃ γ, g * zg γ ∈ s

theorem exists_region : ∃ s : Set (GL n ℝ), IsRegion s := by
  -- Order the eligible representatives by a measurable, injective real coordinate.
  obtain ⟨code, hc⟩ := exists_measurableEmbedding_real (n × n → ℝ)
  let f := code ∘ (ambientVec (n := n))
  have hf : MeasurableEmbedding f := hc.comp openEmbedding_ambientVec.measurableEmbedding
  refine ⟨eligible ∩ {g | ∀ γ, g * zg γ ∈ eligible → f g ≤ f (g * zg γ)},
    measurable_eligible.inter ?_, Set.inter_subset_left, ?_, ?_⟩
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun γ => ?_
    have m := (measurable_id (α := GL n ℝ)).mul_const (zg γ)
    simp only [imp_iff_not_or, Set.ofPred_or]
    exact (measurable_eligible.preimage m).compl.union
      (measurableSet_le hf.measurable (hf.measurable.comp m))
  · intro g hg γ h
    have le : f (g * zg γ) ≤ f g := by simpa using h.2 γ⁻¹ (by simpa using hg.1)
    apply closedEmbedding_zg.injective
    have eq : g * zg γ = g := hf.injective (le.antisymm (hg.2 γ h.1))
    exact mul_left_cancel (eq.trans (by simp : g = g * zg 1))
  · intro g
    obtain ⟨γ, hγ, least⟩ := Set.exists_min_image _ (fun γ => f (g * zg γ))
      (finite_eligible g) (exists_eligible g)
    refine ⟨γ, hγ, fun δ hδ => ?_⟩
    simpa [mul_assoc] using least (γ * δ) (by simpa [mul_assoc] using hδ)

def region : Set (GL n ℝ) := exists_region.choose

theorem isRegion : IsRegion (region (n := n)) := exists_region.choose_spec

def body : Set (GL n ℝ) := region ∩ band
theorem measurable_body : MeasurableSet (body (n := n)) := isRegion.measurable.inter measurable_band

def μ : Measure (GL n ℝ) := vol.restrict body

theorem μ_apply (s : Set (GL n ℝ)) : μ s = vol (s ∩ body) := Measure.restrict_apply' measurable_body

theorem μ_supported : ∀ᵐ g ∂μ, g ∈ body (n := n) := ae_restrict_mem measurable_body

def adjust (g : GL n ℝ) := (isRegion.cover g).choose

def returnTo (g : GL n ℝ) := g * zg (adjust g)
theorem return_eq (g : GL n ℝ) : returnTo g = g * zg (adjust g) := rfl

theorem return_mem (g : GL n ℝ) : returnTo g ∈ region := (isRegion.cover g).choose_spec

theorem unique {g : GL n ℝ} {γ δ} (hγ : g * zg γ ∈ region) (hδ : g * zg δ ∈ region) : γ = δ :=
  inv_mul_eq_one.mp (isRegion.sep _ hγ (γ⁻¹ * δ) (by simpa [mul_assoc]))

theorem return_of_mem {g : GL n ℝ} {γ} (h : g * zg γ ∈ region) : returnTo g = g * zg γ := by
  rw [return_eq, unique (return_mem g) h]

@[simp]
theorem abdet_return (g : GL n ℝ) : abdet (returnTo g) = abdet g := by simp [return_eq, abdet_mul]

theorem return_body {g : GL n ℝ} (h : g ∈ band) : returnTo g ∈ body :=
  ⟨return_mem _, by simpa [band] using h⟩

theorem return_preimage (s : Set (GL n ℝ)) : returnTo ⁻¹' s = ⋃ γ, (· * zg γ) ⁻¹' (s ∩ region) := by
  ext g
  rw [Set.mem_iUnion, Set.mem_preimage]
  constructor
  · exact fun h => ⟨adjust g, h, return_mem g⟩
  · rintro ⟨γ, h⟩
    rw [return_of_mem h.2]
    exact h.1

theorem measurable_return : Measurable (returnTo (n := n)) := by
  intro s hs
  rw [return_preimage]
  exact MeasurableSet.iUnion fun γ =>
    (hs.inter isRegion.measurable).preimage (measurable_id.mul_const _)

theorem μ_pos : 0 < μ (Set.univ : Set (GL n ℝ)) := by
  rw [μ_apply, Set.univ_inter]
  by_contra! h
  apply (vol_band_pos (n := n)).ne'
  have sub : band ⊆ ⋃ γ : GL n ℤ, (fun g => 1*g*zg γ) ⁻¹' body := by
    simp only [one_mul]
    exact fun g hg => Set.mem_iUnion.mpr ⟨adjust g, return_body hg⟩
  refine measure_mono_null sub (measure_iUnion_null fun γ => ?_)
  rw [vol_preimage abdet_one (abdet_zg _) measurable_body]
  exact nonpos_iff_eq_zero.mp h

/-- Decompose a return event by the unique integral change of basis.
The starting set `t` need not lie in the region. -/
private theorem vol_return (a : GL n ℝ) {s t : Set (GL n ℝ)}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    : vol ((fun g => returnTo (a * g)) ⁻¹' s ∩ t) =
      ∑' γ, vol ((fun g => a * g * zg γ) ⁻¹' (s ∩ region) ∩ t) := by
  change vol ((a * ·) ⁻¹' (returnTo ⁻¹' s) ∩ t) = _
  rw [return_preimage, Set.preimage_iUnion, Set.iUnion_inter]
  apply measure_iUnion
  · intro γ δ ne
    exact Set.disjoint_left.mpr fun _ h k => ne (unique h.1.2 k.1.2)
  · intro γ
    exact (((hs.inter isRegion.measurable).preimage (measurable_id.mul_const (zg γ))).preimage
      (measurable_id.const_mul a)).inter ht

theorem preserving {a : GL n ℝ} (ha : abdet a = 1)
    : MeasurePreserving (fun g => returnTo (a * g)) μ μ := by
  have m : Measurable (fun g => returnTo (a * g)) :=
    measurable_return.comp (measurable_id.const_mul a)
  refine ⟨m, ?_⟩
  ext s hs
  rw [Measure.map_apply m hs, μ_apply, μ_apply]
  -- Count the same transitions backwards, pairing γ with γ⁻¹.
  have back := vol_return a⁻¹ MeasurableSet.univ (hs.inter measurable_body)
  simp only [Set.preimage_univ, Set.univ_inter] at back
  rw [← (Equiv.inv (GL n ℤ)).tsum_eq] at back
  rw [vol_return a hs measurable_body, back]
  refine tsum_congr fun γ => ?_
  have mγ : MeasurableSet ((fun g => a⁻¹ * g * zg γ⁻¹) ⁻¹' region ∩ (s ∩ body)) :=
    (isRegion.measurable.preimage (by fun_prop)).inter (hs.inter measurable_body)
  refine Eq.trans ?_ (vol_preimage ha (abdet_zg γ) mγ)
  congr 1
  ext g
  simp [body, band, abdet_mul, ha, ← mul_assoc, and_assoc, and_left_comm, and_comm]

end OAI.NumberTheory.RankCircuits.Frames
