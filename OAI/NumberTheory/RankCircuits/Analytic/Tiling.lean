/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# A little tiling API

For lattice counting and Poisson summation. We only use translations
of a bounded measurable fundamental tile.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

open Set MeasureTheory

variable {G E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- Bounded fundamental tile, recording log volume. -/
structure Tiling (e : G → E) (v : ℝ) where
  base : Set E
  rad : ℝ
  one_le_rad : 1 ≤ rad
  norm_le_rad (y) : y ∈ base → ‖y‖ ≤ rad
  meas : MeasurableSet base
  vol : volume base = ENNReal.ofReal (Real.exp v)
  partitions (x : E) : ∃! g, x - e g ∈ base

namespace Tiling

variable {e : G → E} {v : ℝ} (T : Tiling e v)

/-- Cell of an element. -/
def cell (g : G) : Set E := (fun x ↦ x - e g) ⁻¹' T.base

lemma cell_disjoint : Pairwise (Function.onFun Disjoint T.cell) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun {x} h h' ↦
    hne ((T.partitions x).unique h h')

variable [BorelSpace E] [Measure.IsAddRightInvariant (volume : Measure E)]

omit [Measure.IsAddRightInvariant (volume : Measure E)] in
lemma cell_meas (g : G) : MeasurableSet (T.cell g) :=
  T.meas.preimage (measurable_id'.sub_const _)

lemma cell_vol (g : G) : volume (T.cell g) = ENNReal.ofReal (Real.exp v) := by
  simpa [cell, sub_eq_add_neg] using T.vol

lemma finiteUnion_vol (s : Finset G) :
    volume (⋃ g ∈ s, T.cell g) = s.card * ENNReal.ofReal (Real.exp v) := by
  rw [measure_biUnion_finset _ (fun _ _ ↦ T.cell_meas _)]
  · simp [T.cell_vol]
  · exact fun _ _ _ _ hne ↦ T.cell_disjoint hne

lemma card_upper (s : Finset G) (b : Set E)
    (hs : ∀ g ∈ s, ∀ x, ‖x - e g‖ ≤ T.rad → x ∈ b) :
    s.card * ENNReal.ofReal (Real.exp v) ≤ volume b := by
  rw [← T.finiteUnion_vol]
  exact measure_mono (iUnion₂_subset fun g hg _ hx ↦ hs g hg _ (T.norm_le_rad _ hx))

lemma card_lower (s : Finset G) (b : Set E)
    (hs : ∀ x ∈ b, ∀ g, ‖x - e g‖ ≤ T.rad → g ∈ s) :
    volume b ≤ s.card * ENNReal.ofReal (Real.exp v) := by
  rw [← T.finiteUnion_vol]
  refine measure_mono fun x hx ↦ ?_
  obtain ⟨g, hg, -⟩ := T.partitions x
  exact mem_iUnion₂.mpr ⟨g, hs x hx g (T.norm_le_rad _ hg), hg⟩

lemma log_upper (s : Finset G) (hsne : s.Nonempty) (b : Set E)
    (hs : ∀ g ∈ s, ∀ x, ‖x - e g‖ ≤ T.rad → x ∈ b)
    (a : ℝ) (hb : volume b ≤ ENNReal.ofReal (Real.exp a)) :
    Real.log s.card + v ≤ a := by
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by exact_mod_cast hsne.card_pos)]
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact (T.card_upper s b hs).trans hb

lemma log_lower (s : Finset G) (b : Set E)
    (hs : ∀ x ∈ b, ∀ g, ‖x - e g‖ ≤ T.rad → g ∈ s)
    (a : ℝ) (hb : ENNReal.ofReal (Real.exp a) ≤ volume b) :
    s.Nonempty ∧ a ≤ Real.log s.card + v := by
  have h : Real.exp a ≤ s.card * Real.exp v := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact hb.trans (T.card_lower s b hs)
  have hc : 0 < (s.card : ℝ) := pos_of_mul_pos_left ((Real.exp_pos _).trans_le h)
    (by positivity)
  refine ⟨Finset.card_pos.mp (by exact_mod_cast hc), ?_⟩
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log hc]

end Tiling

/-- Product tiling. -/
def Tiling.power
    {e : G → E} {v : ℝ} [SigmaFinite (volume : Measure E)] (T : Tiling e v) (ι : Type*) [Fintype ι]
    : Tiling (fun (g : ι → G) (i : ι) ↦ e (g i)) (Fintype.card ι * v) where
  base := univ.pi (fun _ ↦ T.base)
  rad := T.rad
  one_le_rad := T.one_le_rad
  norm_le_rad y hy := by
    rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans T.one_le_rad)]
    exact fun i ↦ T.norm_le_rad _ (hy i trivial)
  meas := MeasurableSet.univ_pi (fun _ ↦ T.meas)
  vol := by
    simp [volume_pi, Measure.pi_pi, T.vol, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_pos _).le]
  partitions x := by
    choose g hg hu using fun i ↦ T.partitions (x i)
    exact ⟨g, fun i _ ↦ hg i, fun _ h ↦ funext fun i ↦ hu i _ (h i trivial)⟩

variable {ι : Type*} [Fintype ι]

/-- Tiling via a basis matrix. -/
theorem tiling_basis
    [DecidableEq ι] [AddCommGroup G]
    (e : ι → G →+ ℝ) (b : Module.Basis ι ℤ G) (v : ℝ)
    (h : |(Matrix.of fun i j ↦ e i (b j)).det| = Real.exp v)
    : ∃ T : Tiling (fun g i ↦ e i g) v, T.rad = 1 + ∑ j, ‖fun i ↦ e i (b j)‖ := by
  let A := Matrix.of fun i j ↦ e i (b j)
  have hA : |LinearMap.det A.toLin'| = Real.exp v := by
    rwa [← LinearMap.det_toMatrix', LinearMap.toMatrix'_toLin']
  let f := A.toLin'.equivOfDetNeZero (abs_pos.mp (hA ▸ Real.exp_pos _))
  -- The columns of A are a real basis, and their integer span is the image of G.
  let β := (Pi.basisFun ℝ ι).map f
  have hβ (j : ι) : β j = fun i ↦ e i (b j) := by
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change A.mulVec (Pi.single j 1) = _
    rw [Matrix.mulVec_single_one]
    rfl
  let lattice := Submodule.span ℤ (Set.range β)
  let eL : G ≃ₗ[ℤ] lattice := b.equiv (β.restrictScalars ℤ) (Equiv.refl ι)
  let linearE : G →ₗ[ℤ] (ι → ℝ) := LinearMap.pi fun i ↦ (e i).toIntLinearMap
  have hlinear : lattice.subtype.comp eL.toLinearMap = linearE := by
    apply b.ext
    intro j
    change (eL (b j) : ι → ℝ) = fun i ↦ e i (b j)
    dsimp only [eL]
    rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.restrictScalars_apply]
    exact hβ j
  have embeds (g : G) : (eL g : ι → ℝ) = fun i ↦ e i g := DFunLike.congr_fun hlinear g
  refine ⟨⟨ZSpan.fundamentalDomain β, 1 + ∑ j, ‖fun i ↦ e i (b j)‖,
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), ?_,
    ZSpan.fundamentalDomain_measurableSet β, ?_, ?_⟩, rfl⟩
  · intro y hy
    simpa only [ZSpan.fract_eq_self.mpr hy, hβ] using
      (ZSpan.norm_fract_le β y).trans (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 from zero_le_one))
  · have hmat : Matrix.of β = A.transpose := Matrix.ext fun i j ↦ congrFun (hβ i) j
    rw [ZSpan.volume_fundamentalDomain, hmat, Matrix.det_transpose, h]
  · intro x
    refine ((eL.toEquiv.trans (Equiv.neg lattice)).existsUnique_congr fun g ↦ ?_).mpr
      (ZSpan.exist_unique_vadd_mem_fundamentalDomain β x)
    change x - (fun i ↦ e i g) ∈ _ ↔ -(eL g : ι → ℝ) + x ∈ _
    rw [embeds, sub_eq_add_neg, add_comm]

end OAI.NumberTheory.RankCircuits.HR
