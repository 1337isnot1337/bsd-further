/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Wave
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Candles

/-!
# Definitions for the fiber API

* `Flake`: units away from the cusps and at every translate of the Gauss place.
* Cusp packet (`Sprue`): extract an approximate root of t at a cusp
  above t = 0; detect the upper-unipotent stabilizer. The test is the
  residue there of f^e/t, a unit also after vertical reduction; translating
  it by any level group element other than upper unipotents makes it zero,
  for some choice of f depending on that element.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

/--
Unit horizontally except possibly at cusps, and unit for all
translates of the Gauss place.
-/
structure Flake (v : AbsoluteValue ℂ ℝ) (x : X) : Prop where
  horiz (w) (hw : XPlace w) (hc : ¬ Cusp w) : w x = 1
  vert (a : CX) : gaussV v (a • x) = 1

/-- Column action. -/
def column {R : Type*} [CommRing R] (g : GL2 R) (T : R × R) : R × R :=
  (g.a * T.1 + g.b * T.2, g.c * T.1 + g.d * T.2)

/-- A test at the chosen cusp. -/
structure Riser
    (v : AbsoluteValue ℂ ℝ) (N : ℕ) (K : Subfield ℂ) (t : X) (w : AbsoluteValue X ℝ) (f R : X)
    : Prop where
  mem : f ∈ fiber N K
  flake : Flake v f
  bounds (u) (hu : XPlace u) (h : u t < 1) : u f ≤ 1 ∧ u R ≤ 1
  good : ∃ c ∈ K, v c = 1 ∧ w (R - constX c) < 1

/-- A packet of cusp tests. -/
structure Sprue
    (v : AbsoluteValue ℂ ℝ)
    (b N : ℕ) [NeZero N]
    (K : Subfield ℂ) (t : X) (w : AbsoluteValue X ℝ) (k₀ : KA)
    : Prop where
  place : XPlace w
  above : w t < 1
  det : KA.det k₀ = 1
  test (a : CX) (h : a.base = 1) (k : KA) (ha : a.ga = ig k) (hk : k ∈ (Level.full b).ka)
    : ∃ f R,
      R = f ^ (N / b) / t ∧ Riser v N K t w f R
        ∧ (1 ≤ w (a • R) → ∃ x, KA.res N (k₀ * k * k₀⁻¹) = GL2.upper x)

namespace Flake

variable {v : AbsoluteValue ℂ ℝ} {x y : X}

lemma gauss (hx : Flake v x) : gaussV v x = 1 := by
  simpa only [one_smul] using hx.vert 1

lemma ne_zero (hx : Flake v x) : x ≠ 0 := by
  rintro rfl
  simpa using hx.gauss

lemma make (hv : IsNonarchimedean v)
    (h : ∀ w, XPlace w → ¬ Cusp w → w x = 1)
    (g : ∀ a : CX, a.ga ∈ Set.range ig → gaussV v (a • x) = 1) :
    Flake v x where
  horiz := h
  vert a := by
    obtain ⟨b,hb,_,e⟩ := gauss_ride_integral hv a
    exact (e x).trans (g b hb)

lemma smul (hx : Flake v x) (a : CX) : Flake v (a • x) where
  horiz w hw hc := hx.horiz _ (hw.ride a) ((cusp_ride hw a).not.mpr hc)
  vert b := by rw [← mul_smul, hx.vert]

lemma mul (hx : Flake v x) (hy : Flake v y) : Flake v (x * y) where
  horiz w hw hc := by rw [map_mul, hx.horiz w hw hc, hy.horiz w hw hc, mul_one]
  vert a := by rw [← companion_apply, map_mul, map_mul,
    companion_apply, companion_apply, hx.vert, hy.vert, mul_one]

lemma inv (hx : Flake v x) : Flake v x⁻¹ where
  horiz w hw hc := by rw [map_inv₀, hx.horiz w hw hc, inv_one]
  vert a := by rw [← companion_apply, map_inv₀, map_inv₀, companion_apply, hx.vert, inv_one]

lemma div (hx : Flake v x) (hy : Flake v y) : Flake v (x / y) :=
  (div_eq_mul_inv x y).symm ▸ hx.mul hy.inv

lemma pow (hx : Flake v x) (n : ℕ) : Flake v (x ^ n) where
  horiz w hw hc := by rw [map_pow, hx.horiz w hw hc, one_pow]
  vert a := by rw [← companion_apply, map_pow, map_pow, companion_apply, hx.vert, one_pow]

end Flake

end OAI.NumberTheory.RankCircuits.XL.Analytic
