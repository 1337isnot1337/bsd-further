/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.HeckeWeil.AR.Polar
public import OAI.NumberTheory.HeckeWeil.AR.Cost
public import OAI.NumberTheory.HeckeWeil.AR.WithTop

/-!
# Convex costs on CAT(0) spaces

Geodesic convexity for functions with values in `WithTop ℝ`, expressed
equivalently through finite upper bounds. See `ConeCost` for minimization
when the cost is positively homogeneous.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open scoped unitInterval

variable {X : Type*} [Cat X] {f g : X → WithTop ℝ}

lemma GeoConvex.bound (hf : GeoConvex f) {x y : X} {a b : ℝ}
    (hx : f x ≤ a) (hy : f y ≤ b) (t : I) :
    f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b : ℝ) := by
  rw [WithTop.coe_add, WithTop.coe_mul, WithTop.coe_mul]
  exact (hf x y t).trans (add_le_add (WT.mul_le (sub_nonneg.mpr t.property.2) hx)
    (WT.mul_le t.property.1 hy))

/-- Convexity by testing the real epigraph. -/
lemma GeoConvex.of_bound
    (h : ∀ {x y : X} {a b : ℝ}, f x ≤ a → f y ≤ b → ∀ t : I,
      f (chord x y t) ≤ ↑((1 - (t : ℝ)) * a + t * b : ℝ)) :
    GeoConvex f := by
  intro x y t
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rcases eq_or_ne t 1 with rfl | hs
  · simp
  cases hx : f x with
  | top =>
    rw [WithTop.mul_top (show (↑(1 - (t : ℝ) : ℝ) : WithTop ℝ) ≠ 0 by
      intro e
      exact hs (Subtype.ext (sub_eq_zero.mp (WithTop.coe_inj.mp e)).symm)), WithTop.top_add]
    exact le_top
  | coe a =>
    cases hy : f y with
    | top =>
      rw [WithTop.mul_top (by simpa using ht), WithTop.add_top]
      exact le_top
    | coe b =>
      rw [← WithTop.coe_mul, ← WithTop.coe_mul, ← WithTop.coe_add]
      exact h hx.le hy.le t

lemma geoConvex_coe {f : X → ℝ} : GeoConvex (fun x => ↑(f x)) ↔
    ∀ x y (t : I), f (chord x y t) ≤ (1 - (t : ℝ)) * f x + t * f y := by
  simp only [GeoConvex, ← WithTop.coe_mul, ← WithTop.coe_add, WithTop.coe_le_coe]

lemma GeoConvex.add (hf : GeoConvex f) (hg : GeoConvex g) :
    GeoConvex (fun x => f x + g x) := by
  intro x y t
  rw [WT.mul_add, WT.mul_add, add_add_add_comm]
  exact add_le_add (hf ..) (hg ..)

lemma GeoConvex.mul (hf : GeoConvex f) {c : ℝ} (hc : 0 ≤ c) :
    GeoConvex (fun x => ↑c * f x) := by
  intro x y t
  apply (WT.mul_le hc (hf x y t)).trans
  rw [WT.mul_add, mul_left_comm, mul_left_comm _ _ (f y)]

end OAI.NumberTheory.HeckeWeil.AR
