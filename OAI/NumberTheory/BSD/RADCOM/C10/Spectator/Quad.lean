/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Defs
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.PartitionOfUnity

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Filter MeasureTheory
open scoped Classical Topology

/-- Finite positive-weight quadrature rule. -/
structure Quad (Ω : Samples) where
  I : Type
  [fin : Fintype I]
  pt : I → Ω
  wt : I → ℝ
  pos : ∀ i, 0 < wt i
  sum_one : ∑ i, wt i = 1

attribute [instance] Quad.fin

namespace Quad

variable {Ω : Samples}

def avg (q : Quad Ω) (f : Ω → ℝ) : ℝ := ∑ i, q.wt i * f (q.pt i)

/-- Independent power. Use the classical equality instance on `C`. -/
@[instance_reducible]
def pi (q : Quad Ω) (C : Type) [Fintype C] : Quad (Ω.power C) where
  I := C → q.I
  pt t c := q.pt (t c)
  wt t := ∏ c, q.wt (t c)
  pos t := Finset.prod_pos fun _ _ => q.pos _
  sum_one := (Fintype.prod_sum (fun _ : C => q.wt)).symm.trans (by simp [q.sum_one])

lemma pi_wt (q : Quad Ω) (C : Type) [Fintype C] (t : C → q.I) :
    (q.pi C).wt t = ∏ c, q.wt (t c) := rfl

/--
Mesh certificate via a continuous partition (literally subordinate;
sum possibly deficient on a null set).
-/
def Mesh (q : Quad Ω) (r : ℝ) : Prop :=
  ∃ u : q.I → Ω → ℝ,
    (∀ i, Continuous (u i)) ∧ (∀ i ω, 0 ≤ u i ω) ∧ (∀ ω, ∑ i, u i ω ≤ 1)
      ∧ (∀ i, ∫ ω, u i ω ∂Ω.μ = q.wt i) ∧ ∀ i ω, u i ω ≠ 0 → dist (q.pt i) ω ≤ r

lemma Mesh.pi {q : Quad Ω} {r : ℝ} (hq : q.Mesh r) (hr : 0 ≤ r)
    (C : Type) [Fintype C] : (q.pi C).Mesh r := by
  obtain ⟨u, hc, hn, hs, hw, h⟩ := hq
  refine ⟨fun t ω => ∏ c, u (t c) (ω c), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t => continuous_finsetProd _ fun c _ => (hc _).comp (continuous_apply c)
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => hn ..
  · intro ω
    exact (Fintype.prod_sum (fun c i => u i (ω c))).symm.trans_le
      (Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hn ..)
        (fun _ _ => hs _))
  · intro t
    exact (integral_fintype_prod_eq_prod (fun c => u (t c))).trans
      (Finset.prod_congr rfl fun _ _ => hw _)
  · exact fun t ω hnz => (dist_pi_le_iff hr).mpr fun c =>
      h _ _ (Finset.prod_ne_zero_iff.mp hnz c (Finset.mem_univ _))

private theorem int {f : Ω → ℝ} (h : Continuous f) : Integrable f Ω.μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma Mesh.bound {q : Quad Ω} {r : ℝ} (hq : q.Mesh r)
    {f g : Ω → ℝ} (hg : Continuous g) {ε : ℝ}
    (hfg : ∀ ω' ω, dist ω' ω ≤ r → dist (f ω') (g ω) ≤ ε) :
    dist (q.avg f) (∫ ω, g ω ∂Ω.μ) ≤ ε := by
  obtain ⟨u, hc, hn, hs, hw, h⟩ := hq
  -- The partition is bounded by one and has the same integral as one.
  have ha : ∀ᵐ ω ∂Ω.μ, ∑ i, u i ω = 1 := by
    have hsum := integrable_finsetSum (f := u) Finset.univ fun i _ => int (hc i)
    apply (integral_eq_iff_of_ae_le hsum (integrable_const 1) (.of_forall hs)).mp
    rw [integral_finsetSum _ (fun i _ => int (hc i))]
    simp [hw, q.sum_one]
  let k ω := ∑ i, u i ω * f (q.pt i)
  have hc' (i) : Integrable (fun ω => u i ω * f (q.pt i)) Ω.μ :=
    (int (hc i)).mul_const _
  have hk : Integrable k Ω.μ := integrable_finsetSum _ (fun i _ => hc' i)
  have he : ∫ ω, k ω ∂Ω.μ = q.avg f := by
    simp only [k, integral_finsetSum _ (fun i _ => hc' i), integral_mul_const, hw, avg]
  rw [← he, dist_eq_norm, ← integral_sub hk (int hg)]
  apply le_trans (norm_integral_le_of_norm_le_const (C := ε) ?_) (by simp)
  filter_upwards [ha] with ω hu
  -- Only nodes within the mesh contribute to this convex combination.
  have hball := (convex_closedBall (g ω) ε).finsum_mem
    (w := fun i => u i ω) (z := fun i => f (q.pt i))
    (fun i => hn i ω) (by rwa [finsum_eq_sum_of_fintype])
    (fun i hi => Metric.mem_closedBall.mpr (hfg _ _ (h i ω hi)))
  simpa only [k, finsum_eq_sum_of_fintype, smul_eq_mul, dist_eq_norm] using
    Metric.mem_closedBall.mp hball

lemma exists_mesh (Ω : Samples) {r : ℝ} (hr : 0 < r) :
    ∃ q : Quad Ω, q.Mesh r := by
  obtain ⟨T, -, hfin, hcover⟩ :=
    (isCompact_univ (X := Ω)).finite_cover_balls hr
  let := hfin.fintype
  obtain ⟨u, hu⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : T => Metric.ball i.val r) (fun _ => Metric.isOpen_ball)
    (by simpa only [Set.iUnion_subtype] using hcover)
  have hs (ω : Ω) : ∑ i, u i ω = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact u.sum_eq_one (Set.mem_univ ω)
  -- Discard the functions of zero integral to give each node positive weight.
  let w i := ∫ ω, u i ω ∂Ω.μ
  have hw : ∑ i, w i = 1 := by
    unfold w
    rw [← integral_finsetSum _ (fun i _ => int (u i).continuous)]
    simp [hs]
  let S := Finset.univ.filter fun i => w i ≠ 0
  let q : Quad Ω :=
    { I := S, pt := fun i => i.val, wt := fun i => w i,
      pos := fun i => (integral_nonneg (u.nonneg i)).lt_of_ne
        (Finset.mem_filter.mp i.property).2.symm
      sum_one := by
        rw [Finset.sum_coe_sort S w]
        exact (Finset.sum_filter_ne_zero _).trans hw }
  refine ⟨q, fun i => u i, fun i => (u i).continuous, fun i => u.nonneg i, ?_, fun _ => rfl, ?_⟩
  · intro ω
    rw [Finset.sum_coe_sort S (fun i => u i ω)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun i => u.nonneg i ω).trans_eq (hs ω)
  · intro i ω h
    exact (Metric.mem_ball'.mp (hu i.val (subset_tsupport _ h))).le

/-- Split each occurrence into n copies. -/
@[instance_reducible]
def split (q : Quad Ω) (n : ℕ) (hn : 0 < n) : Quad Ω where
  I := q.I × Fin n
  pt p := q.pt p.1
  wt p := q.wt p.1 / n
  pos p := div_pos (q.pos _) (by positivity)
  sum_one := by
    have h (x : ℝ) : (n : ℝ) * (x / n) = x := mul_div_cancel₀ _ (by positivity)
    simp [Fintype.sum_prod_type, h, q.sum_one]

lemma Mesh.split {q : Quad Ω} {r : ℝ} (hq : q.Mesh r) (n : ℕ) (hn : 0 < n) :
    (q.split n hn).Mesh r := by
  obtain ⟨u, hc, hu, hs, hw, h⟩ := hq
  refine ⟨fun i ω => u i.1 ω / n, fun i => (hc i.1).div_const _,
    fun _ _ => div_nonneg (hu ..) (by positivity), ?_, ?_, ?_⟩
  · intro ω
    change ∑ i : q.I × Fin n, u i.1 ω / n ≤ 1
    have hc' (x : ℝ) : (n : ℝ) * (x / n) = x := mul_div_cancel₀ _ (by positivity)
    simpa [Fintype.sum_prod_type, hc'] using hs ω
  · intro i
    rw [integral_div, hw]
    rfl
  · intro i ω hi
    exact h _ _ (fun he => hi (by simp only [he, zero_div]))

lemma exists_quad (Ω : Samples) (δ : Ω → ℝ) (k : ℕ) :
    ∃ q : Quad Ω, q.Mesh (1 / (k + 1)) ∧
      ((∀ ω, 0 < δ ω) → ∀ i, q.wt i < δ (q.pt i)) := by
  obtain ⟨q, hq⟩ := exists_mesh Ω (r := 1 / (k + 1)) (by positivity)
  by_cases h : ∀ ω, 0 < δ ω
  · have he : ∀ᶠ n : ℕ in atTop, ∀ i, q.wt i / n < δ (q.pt i) :=
      eventually_all.mpr fun i =>
        (tendsto_const_div_atTop_nhds_zero_nat _).eventually (gt_mem_nhds (h _))
    obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop 0).and he).exists
    exact ⟨q.split n hn, hq.split n hn, fun _ i => hn' i.1⟩
  · exact ⟨q, hq, fun h' => (h h').elim⟩

variable {ι Z : Type*} [TopologicalSpace Z]

/-- Joint continuity suffices for varying parameter and shrinking mesh. -/
lemma tendsto_avg {q : ι → Quad Ω} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hq : ∀ i, (q i).Mesh (r i))
    {z : ι → Z} {x : Z} (hz : Tendsto z l (𝓝 x))
    {f : Z → Ω → ℝ} (hf : Continuous (Function.uncurry f)) :
    Tendsto (fun i => (q i).avg (f (z i))) l (𝓝 (∫ ω, f x ω ∂Ω.μ)) := by
  let F : C(Z × Ω, ℝ) := ⟨Function.uncurry f, hf⟩
  -- Vary the parameter in the uniform metric, then move the sample at fixed x.
  have hparam := (F.curry.continuous.tendsto x).comp hz
  have hsample := CompactSpace.uniformContinuous_of_continuous (F.curry x).continuous
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hsample _ (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp hparam _ (half_pos hε), hr.eventually (gt_mem_nhds hδ)]
    with i hi hri
  apply Metric.mem_closedBall.mpr
  apply (hq i).bound (F.curry x).continuous
  intro a b hab
  calc
    dist (f (z i) a) (f x b) ≤ dist (f (z i) a) (f x a) + dist (f x a) (f x b) :=
      dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 :=
      add_le_add ((ContinuousMap.dist_apply_le_dist a).trans hi.le) (hclose (hab.trans_lt hri)).le
    _ = ε := add_halves _

end Quad

end OAI.NumberTheory.BSD.RADCOM.C10
