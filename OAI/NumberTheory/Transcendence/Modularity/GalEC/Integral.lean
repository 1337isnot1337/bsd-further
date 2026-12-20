/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Integral changes of Weierstrass equation

If a variable change v carries one integral equation to another,
and v.u is integral, its other coefficients are automatically
integral. In particular if v.u is a unit in the base ring, v is the
image of a variable change over it.

Proof without case distinctions on characteristics.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open WeierstrassCurve Polynomial

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K]

private lemma quartic (a b c : R) (x : K)
    (hx : x^4 = algebraMap R K a * x^2 + algebraMap R K b * x + algebraMap R K c) :
    ∃ r, algebraMap R K r = x := by
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  refine ⟨X^4 - (C a * X^2 + C b * X + C c), ?_, ?_⟩
  · apply monic_X_pow_sub
    compute_degree!
  · simp [hx]

private lemma quadratic (a b : R) (x : K)
    (hx : x^2 = algebraMap R K a * x + algebraMap R K b) :
    ∃ r, algebraMap R K r = x := by
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  refine ⟨X^2 - (C a * X + C b), ?_, ?_⟩
  · apply monic_X_pow_sub
    compute_degree!
  · simp [hx]

variable {W W' : WeierstrassCurve R} {v : VariableChange K}

private lemma clear_pow (u : Kˣ) (n : ℕ) (x : K) :
    (u : K)^n * ((u⁻¹ : Kˣ).val ^ n * x) = x := by
  rw [← mul_assoc, ← mul_pow, u.mul_inv, one_pow, one_mul]

theorem integral_change_coordinates
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (hu : ∃ a, algebraMap R K a = v.u) :
    (∃ r, algebraMap R K r = v.r) ∧
    (∃ s, algebraMap R K s = v.s) ∧
    (∃ t, algebraMap R K t = v.t) := by
  obtain ⟨a,ha⟩ := hu
  have hex : ∃ r, algebraMap R K r = v.r := by
    apply quartic W.b₄ (2*W.b₆ + a^6*W'.b₆) (W.b₈ - a^8 * W'.b₈)
    simp only [map_add, map_mul, map_ofNat, map_pow, map_sub, ha]
    rw [← map_b₄, ← map_b₆, ← map_b₆, ← map_b₈, ← map_b₈, ← h,
      variableChange_b₆, clear_pow, variableChange_b₈, clear_pow]
    ring
  refine ⟨hex,?_⟩
  obtain ⟨r,hr⟩ := hex
  constructor
  · apply quadratic (-W.a₁) (W.a₂ + 3*r - a^2 * W'.a₂)
    simp only [map_add, map_mul, map_ofNat, map_pow, map_sub, map_neg, ha, hr]
    rw [← map_a₁, ← map_a₂, ← map_a₂, ← h, variableChange_a₂, clear_pow]
    ring
  · apply quadratic (-W.a₃ - r * W.a₁) (W.a₆ + r*W.a₄ + r^2*W.a₂ + r^3 - a^6*W'.a₆)
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, ha, hr]
    rw [← map_a₃, ← map_a₁, ← map_a₆, ← map_a₄, ← map_a₂, ← map_a₆,
      ← h, variableChange_a₆, clear_pow]
    ring

theorem exists_change_of_unit
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (hu : ∃ a : Rˣ, algebraMap R K a = v.u) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • W = W' := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨⟨r,hr⟩,⟨s,hs⟩,⟨t,ht⟩⟩ := integral_change_coordinates h ⟨a,ha⟩
  let w : VariableChange R := ⟨a,r,s,t⟩
  have e : w.map (algebraMap R K) = v := VariableChange.ext (Units.ext ha) hr hs ht
  refine ⟨w,e,WeierstrassCurve.map_injective (IsIntegralClosure.algebraMap_injective R R K) ?_⟩
  beta_reduce
  rw [← map_variableChange, e, h]

end OAI.NumberTheory.Transcendence.Modularity.EC
