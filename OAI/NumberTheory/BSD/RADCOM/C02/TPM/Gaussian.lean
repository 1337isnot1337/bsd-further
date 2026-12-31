/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Ice
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.IceLimits
import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.TensorPrice
import OAI.NumberTheory.Transcendence.TensorRate.FlatLaw
import OAI.NumberTheory.HeckeWeil.T.Width.Basic

/-!
# Gaussian widths on Euclidean flats and tangent widths on patches

We apply the flat law to the rates induced by the price on the patch.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.TPM.Ice

open Filter Topology AffineMap
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.Transcendence.TensorRate
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

variable {S K E : Type} [Field K]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma rates_d (p : Ice S K) (a b : S) :
    p.price.toLabelPrice.d a b = p.dist a b := by
  classical
  rw [LabelPrice.d, Raw.edge_label]
  let f (i : Bool) := if i then b else a
  change p.price.toLabelPrice.width f = _
  have e : (Set.finite_range f).toFinset = {a,b} := by ext; simp [f, eq_comm]
  rw [p.price.toLabelPrice_width, e, QPrice.dist_eq]

private lemma gaussian_of_dist [Infinite K] (p : Ice E K)
    (hd : ∀ x y, p.dist x y = dist x y) {s : Finset E} (hs : s.Nonempty) :
    p.width s = OAI.NumberTheory.HeckeWeil.T.width s := by
  classical
  have := hs.to_subtype
  let q := p.price.toLabelPrice
  have D (a b : E) : q.d a b = p.dist a b := rates_d p a b
  have W {I : Type} [Finite I] [Nonempty I] (g : I → E) :
      q.width g = p.width (Set.finite_range g).toFinset := p.price.toLabelPrice_width g
  have jc : WidthConvex q := by
    intro I _ _ a b z t ht h
    let := Fintype.ofFinite I
    have e (f : I → E) : q.width f = (p.pull f).width Finset.univ := by
      rw [W, QPrice.pull_width, show (Set.finite_range f).toFinset = Finset.univ.image f by ext; simp]
    rw [e, e, e]
    exact p.joint_width _ _ _ _ ht (fun i => by simpa only [Between, D] using h i)
  have sites : (Set.finite_range (Subtype.val : s → E)).toFinset = s := by
    ext
    simp
  have w := W (Subtype.val : s → E)
  rw [sites] at w
  rw [← w]
  exact WidthConvex.flat_of_dist q jc (fun x y => (D x y).trans (hd x y)) hs

/-- Pulling back along a global isometry gives the Gaussian width on the entire flat. -/
public lemma gaussian_eq [Infinite K] [DecidableEq S] (p : Ice S K)
    (f : E → S) (hd : ∀ x y, p.dist (f x) (f y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) :
    p.width (s.image f) = OAI.NumberTheory.HeckeWeil.T.width s := by
  rw [← QPrice.pull_width]
  refine gaussian_of_dist (p.pull f) ?_ hs
  intro x y
  rw [QPrice.pull_dist, hd]

public lemma gaussian_full [Infinite K] (F : Frost E K) {s : Finset E} (hs : s.Nonempty) :
    F.ice.width s = OAI.NumberTheory.HeckeWeil.T.width s :=
  gaussian_of_dist F.ice F.exact_dist hs

public lemma gaussian_tangent [Infinite K] [DecidableEq S] (p : Ice S K) {C : Set E}
    (f : E → S) (hd : ∀ x ∈ C, ∀ y ∈ C, p.dist (f x) (f y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) {z : E} (hz : z ∈ interior C) :
    Tendsto (fun t : ℝ => p.width (s.image fun x => f (lineMap z x t)) / t)
      (𝓝[>] 0) (𝓝 (OAI.NumberTheory.HeckeWeil.T.width s)) := by
  classical
  let q : Ice E K := p.pull (fun x => f (z + x))
  have small (x : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • x ∈ C := by
    have h : Tendsto (fun t : ℝ => z + t • x) (𝓝 0) (𝓝 z) := by
      simpa using (show Continuous (fun t : ℝ => z + t • x) by fun_prop).tendsto 0
    exact (h.mono_left nhdsWithin_le_nhds) (mem_interior_iff_mem_nhds.mp hz)
  have d {x y : E} (hx : z + x ∈ C) (hy : z + y ∈ C) : q.dist x y = dist x y := by
    rw [QPrice.pull_dist, hd _ hx _ hy, dist_add_left]
  have atZero : z + (0 : E) ∈ C := by simpa using interior_subset hz
  have mono {X : Type} [Finite X] (L : Layout E X) (T : X → K) :
      ∃ b : ℝ, 0 < b ∧ MonotoneOn (fun r : ℝ => q.real (L.map (r • ·)) T / r) (Set.Ioo 0 b) := by
    have inside : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ L.supp, z + t • x ∈ C := by
      simpa using (eventually_all_finset L.finite_supp.toFinset).mpr (fun x _ => small x)
    obtain ⟨b, hb, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp inside
    refine ⟨b, hb, ?_⟩
    intro a ha c hc hac
    have ht : a / c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos ha.1 hc.1).le, (div_le_one hc.1).mpr hac⟩
    have seg (x) (hx : x ∈ L.supp) : q.Between (a / c) 0 (c • x) (a • x) := by
      have ca := h ha x hx
      have cc := h hc x hx
      rw [Between, d atZero ca, d atZero cc, d ca cc, dist_zero_left, dist_zero_left, dist_eq_norm,
        ← sub_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ha.1.le,
        Real.norm_of_nonneg hc.1.le, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hac)]
      have hc' := hc.1.ne'
      constructor <;> field_simp
      ring
    have v := q.joint L T (fun _ => 0) (c • ·) (a • ·) ht seg
    apply (div_le_iff₀' ha.1).mpr
    simpa only [Layout.map_const, atom, mul_zero, zero_add, div_mul_eq_mul_div,
      mul_div_assoc] using v
  obtain ⟨F, hF⟩ := q.homogenize_local Charts.euclidean
    (fun x y => ((small x).and (small y)).mono fun t h => d h.1 h.2) mono
  let u := s.image (-z + ·)
  have h : Tendsto (fun t : ℝ => (q.pull (t • ·)).width u / t)
      (𝓝[>] 0) (𝓝 (F.ice.width u)) := by
    simp only [QPrice.width, QPrice.pull_real, div_right_comm _ (Real.log 2)]
    exact (hF ..).div_const _
  rw [gaussian_full F (hs.image _), HeckeWeil.T.width_isometry (isometry_add_left (-z))] at h
  apply h.congr
  intro t
  rw [QPrice.pull_width, QPrice.pull_width, Finset.image_image]
  unfold u
  rw [Finset.image_image]
  congr 3
  ext x
  simp only [Function.comp_apply, lineMap_apply_module', sub_eq_add_neg, add_comm z, add_comm (-z)]

public lemma gaussian_le [Infinite K] [DecidableEq S] (p : Ice S K)
    (f : E → S) (hd : ∀ x y, p.dist (f x) (f y) = dist x y)
    {s : Finset E} (hs : s.Nonempty) :
    OAI.NumberTheory.HeckeWeil.T.width s ≤ p.width (s.image f) :=
  (p.gaussian_eq f hd hs).ge

end OAI.NumberTheory.BSD.RADCOM.TPM.Ice
