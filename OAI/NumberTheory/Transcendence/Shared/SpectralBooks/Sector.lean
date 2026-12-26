/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

public import Mathlib.Analysis.Normed.Module.Basic

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Busemann convex sectors

For a pair of geodesic segments with equal basepoint, and with distances proportional
at equal times, the interpolating sector has seminorm geometry.
See `sectorMap_triangle_seminorm`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- OAI/Geometry/HyperbolicGroups/Basic

/-- A constant-speed metric segment, parametrized on [0,1]. -/
def IsSegment {X : Type*} [MetricSpace X] (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y
    ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y

def IsGeodesic (X : Type*) [MetricSpace X] : Prop := ∀ x y : X, ∃ γ, IsSegment γ x y

end

section -- Sector

open Set

variable {X : Type*} [MetricSpace X]

/-- Metric characterization of the point at parameter `t` on a segment. -/
def SectorFraction (a b z : X) (t : ℝ) : Prop :=
  dist a z = t * dist a b ∧ dist z b = (1 - t) * dist a b

/-- Busemann convexity in its metric-fraction form. -/
def SectorBusemann (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b a' b' z w : X, ∀ t ∈ Icc (0 : ℝ) 1,
    SectorFraction a b z t → SectorFraction a' b' w t
      → dist z w ≤ (1 - t) * dist a a' + t * dist b b'

/-- Choose a metric segment in the geodesic space. -/
noncomputable def sectorSegment (g : IsGeodesic X) (a b : X) : ℝ → X := (g a b).choose

theorem sectorSegment_fraction (g : IsGeodesic X) (a b : X) {t : ℝ} (ht : t ∈ Icc 0 1)
    : SectorFraction a b (sectorSegment g a b t) t := by
  have h : IsSegment (sectorSegment g a b) a b := (g a b).choose_spec
  constructor
  · simpa [h.1, abs_of_nonneg ht.1] using h.2.2 0 (by norm_num) t ht
  · simpa [h.2.1, abs_of_nonpos (sub_nonpos.mpr ht.2)] using h.2.2 t ht 1 (by norm_num)

theorem SectorBusemann.fraction_unique
    (hB : SectorBusemann X)
    {a b z w : X} {t : ℝ}
    (ht : t ∈ Icc 0 1) (hz : SectorFraction a b z t) (hw : SectorFraction a b w t)
    : z = w :=
  dist_le_zero.mp (by simpa using hB a b a b z w t ht hz hw)

/-- Parameter domain of the sector with allowable radii `D`. -/
def sectorDomain (D : Set ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ∈ D}

private theorem sectorRatio_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : v / (u + v) ∈ Icc 0 1 := ⟨
  div_nonneg hv (add_nonneg hu hv),
  div_le_one_of_le₀ (le_add_of_nonneg_left hu) (add_nonneg hu hv)
⟩

/-- The manuscript's sector map. At the origin the parameter `0/0` is zero. -/
noncomputable def sectorMap (g : IsGeodesic X) (a b : ℝ → X) (p : ℝ × ℝ) : X :=
  sectorSegment g (a (p.1 + p.2)) (b (p.1 + p.2)) (p.2 / (p.1 + p.2))

/-- Distances to the two boundary rays at the radius of a sector point. -/
theorem sectorMap_boundary_dist
    (g : IsGeodesic X)
    {a b : ℝ → X} {D : Set ℝ} {c : ℝ} (hsep : ∀ r ∈ D, dist (a r) (b r) = c * r)
    {p : ℝ × ℝ} (hp : p ∈ sectorDomain D)
    : dist (a (p.1 + p.2)) (sectorMap g a b p) = c * p.2
      ∧ dist (sectorMap g a b p) (b (p.1 + p.2)) = c * p.1 := by
  obtain ⟨hu, hv, hD⟩ := hp
  obtain ⟨ha, hb⟩ :=
    sectorSegment_fraction g (a (p.1 + p.2)) (b (p.1 + p.2)) (sectorRatio_mem hu hv)
  change dist _ (sectorMap g a b p) = _ at ha
  change dist (sectorMap g a b p) _ = _ at hb
  rw [hsep _ hD] at ha hb
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · have hu0 : p.1 = 0 := by linarith
    have hv0 : p.2 = 0 := by linarith
    simpa [hu0, hv0] using And.intro ha hb
  · exact ⟨by rw [ha]; field_simp, by rw [hb]; field_simp; ring⟩

/-- Constant-speed paths parametrized by radius take affine parameters to metric fractions. -/
private theorem radial_fraction
    {a : ℝ → X} {D : Set ℝ} {A : ℝ} (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    {r s t : ℝ} (hr : r ∈ D) (hs : s ∈ D) (ht : t ∈ Icc 0 1) (hi : (1 - t) * r + t * s ∈ D)
    : SectorFraction (a r) (a s) (a ((1 - t) * r + t * s)) t := by
  constructor
  · rw [ha _ hr _ hi, ha _ hr _ hs, show r - ((1 - t) * r + t * s) = t * (r - s) by ring, abs_mul,
      abs_of_nonneg ht.1]
    ring
  · rw [ha _ hi _ hs, ha _ hr _ hs, show (1 - t) * r + t * s - s = (1 - t) * (r - s) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    ring

/-- The sector map intertwines affine interpolation with geodesic interpolation. -/
theorem sectorMap_affine
    (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {D : Set ℝ} (hD : Convex ℝ D)
    {A B c : ℝ} (ha : ∀ r ∈ D, ∀ s ∈ D, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ D, ∀ s ∈ D, dist (b r) (b s) = |r-s| * B) (hsep : ∀ r ∈ D, dist (a r) (b r) = c * r)
    {p q : ℝ × ℝ} (hp : p ∈ sectorDomain D) (hq : q ∈ sectorDomain D)
    {t : ℝ} (ht : t ∈ Icc 0 1)
    : sectorMap g a b ((1 - t) • p + t • q)
      = sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t := by
  let k := (1 - t) • p + t • q
  let w := sectorSegment g (sectorMap g a b p) (sectorMap g a b q) t
  have hw : SectorFraction (sectorMap g a b p) (sectorMap g a b q) w t :=
    sectorSegment_fraction g _ _ ht
  have hk₁ : k.1 = (1 - t) * p.1 + t * q.1 := rfl
  have hk₂ : k.2 = (1 - t) * p.2 + t * q.2 := rfl
  have hr : k.1 + k.2 = (1 - t) * (p.1 + p.2) + t * (q.1 + q.2) := by rw [hk₁, hk₂]; ring
  have ht' := sub_nonneg.mpr ht.2
  have hsum : (1 - t) * (p.1 + p.2) + t * (q.1 + q.2) ∈ D := hD hp.2.2 hq.2.2 ht' ht.1 (by ring)
  have hk : k ∈ sectorDomain D := ⟨
    add_nonneg (mul_nonneg ht' hp.1) (mul_nonneg ht.1 hq.1),
    add_nonneg (mul_nonneg ht' hp.2.1) (mul_nonneg ht.1 hq.2.1),
    hr ▸ hsum
  ⟩
  have hp' := sectorMap_boundary_dist g hsep hp
  have hq' := sectorMap_boundary_dist g hsep hq
  have hleft := hB _ _ _ _ _ _ t ht (radial_fraction ha hp.2.2 hq.2.2 ht hsum) hw
  have hright := hB _ _ _ _ _ _ t ht hw (radial_fraction hb hp.2.2 hq.2.2 ht hsum)
  rw [← hr, hp'.1, hq'.1] at hleft
  rw [← hr, hp'.2, hq'.2] at hright
  rw [show (1 - t) * (c * p.2) + t * (c * q.2) = c * k.2 by rw [hk₂]; ring] at hleft
  rw [show (1 - t) * (c * p.1) + t * (c * q.1) = c * k.1 by rw [hk₁]; ring] at hright
  have htr := dist_triangle (a (k.1 + k.2)) w (b (k.1 + k.2))
  rw [hsep _ hk.2.2] at htr
  have hval := sectorMap_boundary_dist g hsep hk
  have hfra :=
    sectorSegment_fraction g (a (k.1 + k.2)) (b (k.1 + k.2)) (sectorRatio_mem hk.1 hk.2.1)
  apply hB.fraction_unique (sectorRatio_mem hk.1 hk.2.1) hfra
  constructor
  · rw [← hfra.1]
    change dist _ w = dist _ (sectorMap g a b k)
    rw [hval.1]
    linarith only [hleft, hright, htr]
  · rw [← hfra.2]
    change dist w _ = dist (sectorMap g a b k) _
    rw [hval.2]
    linarith only [hleft, hright, htr]

/-- Restrictions of the sector map to the two coordinate axes. -/
theorem sectorMap_axes
    (g : IsGeodesic X)
    {a b : ℝ → X} {D : Set ℝ} {c r : ℝ}
    (hsep : ∀ s ∈ D, dist (a s) (b s) = c * s) (hr : 0 ≤ r) (hrD : r ∈ D)
    : sectorMap g a b (r, 0) = a r ∧ sectorMap g a b (0, r) = b r := by
  have h₁ := (sectorMap_boundary_dist g hsep (p := (r, 0)) ⟨hr, le_rfl, by simpa⟩).1
  have h₂ := (sectorMap_boundary_dist g hsep (p := (0, r)) ⟨le_rfl, hr, by simpa⟩).2
  exact ⟨(dist_eq_zero.mp (by simpa using h₁)).symm, dist_eq_zero.mp (by simpa using h₂)⟩

end

section -- SectorChord

/-!
# Comparing affine chords with parallel displacements

Tilt the chord pq towards r. A short initial part of this tilted chord
is precisely the contraction of rs towards p. This compares speeds even
when all four endpoints are on the boundary and the interior is empty.
-/

open Set Filter
open scoped Topology

variable {X E : Type*} [PseudoMetricSpace X] [AddCommGroup E] [Module ℝ E]
variable
  {C : Set E} (H : E → X)
  (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ,
    t ∈ Icc 0 1 → dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
  (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ,
    t ∈ Icc 0 1 → dist (H ((1 - t) • z + t • p)) (H ((1 - t) • z + t • q)) ≤ t * dist (H p) (H q))

variable (hC : Convex ℝ C)

include hseg hcon hC

/-- Compare a chord with the contraction of a parallel chord towards its starting point. -/
private theorem convex_chord_dist_le
    {p q r s : E} (hp : p ∈ C) (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C)
    {c : ℝ} (hc : 0 < c) (he : q - p = c • (s - r))
    : dist (H p) (H q) ≤ c * dist (H r) (H s) := by
  let tilt (a : E) (t : ℝ) := (1 - t) • a + t • r
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have lim (a : E) (ha : a ∈ C) : Tendsto (fun t ↦ H (tilt a t)) (𝓝[>] 0) (𝓝 (H a)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa using (ht.mul_const (dist (H a) (H r))).congr'
      (small.mono fun t h ↦ (hseg a ha r hr t ⟨h.1.le, h.2.le⟩).symm.trans (dist_comm _ _))
  have len := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const c
  rw [sub_zero, one_mul] at len
  apply le_of_tendsto_of_tendsto ((lim p hp).dist (lim q hq)) (len.mul_const _)
  filter_upwards [small, ht.eventually_lt len hc] with t ht hlt
  let d := (1 - t) * c
  have hd : 0 < d := ht.1.trans hlt
  have mem (a : E) (ha : a ∈ C) : tilt a t ∈ C :=
    hC ha hr (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)
  have cut : (1 - t / d) • tilt p t + (t / d) • tilt q t = (1 - t) • p + t • s := by
    have e : tilt q t - tilt p t = d • (s - r) := by
      simp only [tilt, d, add_sub_add_right_eq_sub, ← smul_sub, he, smul_smul]
    rw [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ← smul_sub, e, smul_smul,
      div_mul_cancel₀ _ hd.ne', smul_sub]
    unfold tilt
    abel
  have h := hseg _ (mem p hp) _ (mem q hq) (t / d)
    ⟨div_nonneg ht.1.le hd.le, (div_le_one hd).mpr hlt.le⟩
  rw [cut] at h
  have b := h.symm.trans_le (hcon p hp r hr s hs t ⟨ht.1.le, ht.2.le⟩)
  rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_right_comm, mul_assoc] at b
  exact le_of_mul_le_mul_left b ht.1

/-- Parallel chords have proportional image lengths on any convex domain,
even one without interior. No topology on the parameter space is required. -/
theorem convex_chord_dist_eq
    {p q r s : E} (hp : p ∈ C) (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C)
    {c : ℝ} (hc : 0 < c) (he : q - p = c • (s - r))
    : dist (H p) (H q) = c * dist (H r) (H s) := by
  refine le_antisymm (convex_chord_dist_le H hseg hcon hC hp hq hr hs hc he) ?_
  have he' : s - r = c⁻¹ • (q - p) := by rw [he, inv_smul_smul₀ hc.ne']
  have h := convex_chord_dist_le H hseg hcon hC hr hs hp hq (inv_pos.mpr hc) he'
  simpa only [mul_inv_cancel_left₀ hc.ne'] using mul_le_mul_of_nonneg_left h hc.le

end

section -- SectorTriangleSeminorm

/-!
# A seminorm from parallel chords of a convex domain

An interior neighborhood contains a homothetic copy of each finite
configuration. Proportionality for parallel chords makes the rescaled distance
independent of the copy and turns the triangle inequality into subadditivity.
-/

open Filter Set Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace X]

/--
A constant-speed affine parametrization of a convex domain with nonempty
interior in a Busemann convex space induces a seminorm on its difference space.
-/
theorem convex_seminorm_of_affine
    {C : Set E} (hC : Convex ℝ C) (hI : (interior C).Nonempty)
    (H : E → X)
    (hseg : ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ,
      t ∈ Icc 0 1 → dist (H p) (H ((1 - t) • p + t • q)) = t * dist (H p) (H q))
    (hcon : ∀ z ∈ C, ∀ p ∈ C, ∀ q ∈ C, ∀ t : ℝ,
      t ∈ Icc 0 1 → dist (H ((1 - t) • z + t • p)) (H ((1 - t) • z + t • q)) ≤ t * dist (H p) (H q))
    : ∃ N : Seminorm ℝ E, ∀ p ∈ C, ∀ q ∈ C, dist (H p) (H q) = N (p - q) := by
  classical
  obtain ⟨o, hi⟩ := hI
  have ho := interior_subset hi
  have shrink (v : E) : ∀ᶠ t : ℝ in 𝓝[>] 0, o + t • v ∈ C := by
    have hlim : Tendsto (fun t : ℝ ↦ o + t • v) (𝓝[>] 0) (𝓝 o) := by
      simpa using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).smul_const v).const_add o
    exact hlim (mem_interior_iff_mem_nhds.mp hi)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  choose k hk hkC using fun v ↦ (hpos.and (shrink v)).exists
  let f (v : E) := dist (H o) (H (o + k v • v)) / k v
  have rep {p q : E} (hp : p ∈ C) (hq : q ∈ C) {c : ℝ} (hc : 0 < c) (v : E) (he : q - p = c • v)
      : dist (H p) (H q) = c * f v := by
    calc
      _ = (c / k v) * dist (H o) (H (o + k v • v)) := by
        apply convex_chord_dist_eq H hseg hcon hC hp hq ho (hkC v) (div_pos hc (hk v))
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ (hk v).ne', he]
      _ = _ := by dsimp [f]; ring
  -- Signed parameters let us compare a chord in either orientation.
  have signed {p q : E} (hp : p ∈ C) (hq : q ∈ C) (a : ℝ) (v : E) (he : q - p = a • v) :
      dist (H p) (H q) = ‖a‖ * f v := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [dist_comm, Real.norm_eq_abs, abs_of_neg ha]
      exact rep hq hp (neg_pos.mpr ha) v (by rw [neg_smul, ← he, neg_sub])
    · simp [sub_eq_zero.mp (he.trans (zero_smul _ _))]
    · rw [Real.norm_of_nonneg ha.le, rep hp hq ha v he]
  have fadd (v w : E) : f (v + w) ≤ f v + f w := by
    obtain ⟨t, ht, hv, hvw⟩ := (hpos.and ((shrink v).and (shrink (v + w)))).exists
    have hd := dist_triangle (H o) (H (o + t • v)) (H (o + t • (v + w)))
    rw [rep ho hvw ht (v + w) (by simp), rep ho hv ht v (by simp),
        rep hv hvw ht w (by simp [smul_add]), ← mul_add]
      at hd
    exact le_of_mul_le_mul_left hd ht
  refine ⟨Seminorm.of f fadd (fun a v ↦ ?_), fun p hp q hq ↦ ?_⟩
  · let t := k (a • v)
    have h : o + t • (a • v) ∈ C := hkC _
    have ht : 0 < t := hk _
    have hd := rep ho h ht (a • v) (by simp)
    rw [signed ho h (t * a) v (by rw [add_sub_cancel_left, smul_smul]),
      norm_mul, Real.norm_of_nonneg ht.le, mul_assoc] at hd
    exact (mul_left_cancel₀ ht.ne' hd).symm
  · change dist (H p) (H q) = f (p - q)
    rw [dist_comm]
    simpa using rep hq hp zero_lt_one (p - q) (by simp)


end

section -- SectorTriangle

/-! # The seminorm on the parameter triangle of a bounded sector -/

open Set

/-- Convex radius ranges give convex sector domains. -/
theorem convex_sectorDomain {D : Set ℝ} (hD : Convex ℝ D) : Convex ℝ (sectorDomain D) := by
  intro p hp q hq a b ha hb hab
  refine ⟨
    add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1),
    add_nonneg (mul_nonneg ha hp.2.1) (mul_nonneg hb hq.2.1),
    ?_
  ⟩
  change (a * p.1 + b * q.1) + (a * p.2 + b * q.2) ∈ D
  rw [show (a * p.1 + b * q.1) + (a * p.2 + b * q.2) = a * (p.1 + p.2) + b * (q.1 + q.2) by ring]
  exact hD hp.2.2 hq.2.2 ha hb hab

/-- Every positive-radius sector triangle contains an open rectangle. -/
theorem sectorDomain_Icc_interior_nonempty {R : ℝ} (hR : 0 < R)
    : (interior (sectorDomain (Icc 0 R))).Nonempty := by
  let U := Ioo 0 (R / 2) ×ˢ Ioo 0 (R / 2)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ sectorDomain (Icc 0 R) := fun p ⟨⟨hx, hx'⟩, hy, hy'⟩ ↦
    ⟨hx.le, hy.le, add_nonneg hx.le hy.le, by linarith⟩
  refine ⟨(R / 4, R / 4), interior_maximal hsub hU ?_⟩
  have hquarter : R / 4 ∈ Ioo 0 (R / 2) := ⟨by linarith, by linarith⟩
  exact ⟨hquarter, hquarter⟩

variable {X : Type*} [MetricSpace X]

/-- Distances in the bounded sector, including its edges, are given by a single seminorm. -/
theorem sectorMap_triangle_seminorm
    (g : IsGeodesic X) (hB : SectorBusemann X)
    {a b : ℝ → X} {A B c R : ℝ}
    (hR : 0 < R) (ha : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (a r) (a s) = |r-s| * A)
    (hb : ∀ r ∈ Icc 0 R, ∀ s ∈ Icc 0 R, dist (b r) (b s) = |r-s| * B)
    (hsep : ∀ r ∈ Icc 0 R, dist (a r) (b r) = c * r)
    : ∃ N : Seminorm ℝ (ℝ × ℝ), ∀ p ∈ sectorDomain (Icc 0 R), ∀ q ∈ sectorDomain (Icc 0 R),
      dist (sectorMap g a b p) (sectorMap g a b q) = N (p - q) := by
  let H := sectorMap g a b
  have hfrac
      {p q : ℝ × ℝ} (hp : p ∈ sectorDomain (Icc 0 R)) (hq : q ∈ sectorDomain (Icc 0 R))
      {t : ℝ} (ht : t ∈ Icc 0 1)
      : SectorFraction (H p) (H q) (H ((1 - t) • p + t • q)) t := by
    change SectorFraction _ _ (sectorMap g a b _) _
    rw [sectorMap_affine g hB (convex_Icc _ _) ha hb hsep hp hq ht]
    exact sectorSegment_fraction g _ _ ht
  apply convex_seminorm_of_affine (convex_sectorDomain (convex_Icc _ _))
    (sectorDomain_Icc_interior_nonempty hR) H
  · exact fun _ hp _ hq _ ht ↦ (hfrac hp hq ht).1
  · intro z hz p hp q hq t ht
    simpa using hB _ _ _ _ _ _ t ht (hfrac hz hp ht) (hfrac hz hq ht)

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
