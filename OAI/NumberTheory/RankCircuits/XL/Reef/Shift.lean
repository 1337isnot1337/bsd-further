/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.FieldTheory.Perfect
public import OAI.NumberTheory.RankCircuits.XL.Reef.Hinge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S]

def slide (x y : R) : VariableChange R := ⟨1, x, 0, y⟩

abbrev move (E : WeierstrassCurve R) (x y : R) := slide x y • E

section
variable (E : WeierstrassCurve R) (x y : R)

lemma map_move (f : R →+* S) :
    (move E x y).map f = move (E.map f) (f x) (f y) := by
  unfold move
  rw [← map_variableChange]
  congr 1
  ext <;> simp [VariableChange.map,slide]

lemma move_move (u v) :
    move (move E x y) u v = move E (x+u) (y+v) := by
  unfold move
  rw [← mul_smul]
  congr 1
  ext <;> simp [VariableChange.mul_def,slide,add_comm]

lemma move_a₁ : (move E x y).a₁ = E.a₁ := by
  simp [move,variableChange_a₁,slide]

lemma move_a₂ : (move E x y).a₂ = E.a₂ + 3*x := by
  simp [move,variableChange_a₂,slide]

lemma move_a₃ : (move E x y).a₃ = E.a₃ + x*E.a₁ + 2*y := by
  simp [move,variableChange_a₃,slide]

lemma move_a₄ : (move E x y).a₄ = E.a₄ + 2*x*E.a₂ - y*E.a₁ + 3*x^2 := by
  simp [move,variableChange_a₄,slide]

lemma move_a₆ : (move E x y).a₆ = E.a₆ + x*E.a₄ + x^2*E.a₂ + x^3 - y*E.a₃ - y^2 - x*y*E.a₁ := by
  simp [move,variableChange_a₆,slide]

lemma move_Δ : (move E x y).Δ = E.Δ := by
  simp [move,variableChange_Δ,slide]

lemma move_c₄ : (move E x y).c₄ = E.c₄ := by
  simp [move,variableChange_c₄,slide]

lemma move_b₄ : (move E x y).b₄ = E.b₄ + x*E.b₂ + 6*x^2 := by
  simp [move,variableChange_b₄,slide]

lemma move_b₆ : (move E x y).b₆ = E.b₆ + 2*x*E.b₄ + x^2*E.b₂ + 4*x^3 := by
  simp [move,variableChange_b₆,slide]

end

/-- Translating P to the origin makes the linear part of the equation
`P.dy * (y - m * x)` when the tangent at P has slope m. -/
lemma Pt.Chord.move_tangent {F : Type*} [Field F] {E : WeierstrassCurve F}
    {P : Pt E} {m : F} (c : Pt.Chord P P m) :
    move E P.x P.y = ⟨E.a₁, E.a₂ + 3 * P.x, P.dy, m * P.dy, 0⟩ := by
  rw [c.tangent_eq]
  apply WeierstrassCurve.ext
  · exact move_a₁ ..
  · exact move_a₂ ..
  · simp only [move_a₃, Pt.dy]
    ring
  · simp only [move_a₄, Pt.dx]
    ring
  · simp only [move_a₆]
    linear_combination -Pt.eqn c.left

namespace Hinge
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

variable {x y : F}

lemma b4 (h : Hinge E) : E.b₄ = 0 := by simp [b₄,h.a₃,h.a₄]
lemma b6 (h : Hinge E) : E.b₆ = 0 := by simp [b₆,h.a₃,h.a₆]
lemma c4 (h : Hinge E) : E.c₄ = (E.a₁^2 + 4*E.a₂)^2 := by simp [c₄,h.b4,b₂]

lemma map_iff {K : Type*} [Field K] (f : F →+* K) :
    Hinge (E.map f) ↔ Hinge E := by
  exact ⟨fun h => ⟨by simpa using h.a₃,by simpa using h.a₄,by simpa using h.a₆⟩,
    fun h => ⟨by simp [h.a₃],by simp [h.a₄],by simp [h.a₆]⟩⟩

lemma numerator (h : Hinge (move E x y)) : 18*E.b₆ - E.b₂*E.b₄ = x*E.c₄ := by
  have h4 := h.b4
  have h6 := h.b6
  rw [move_b₄] at h4
  rw [move_b₆] at h6
  rw [c₄]
  linear_combination 18*h6 - (E.b₂ + 12*x)*h4

variable [PerfectField F]

open Polynomial in
/-- A cubic with zero discriminant over a perfect field has a repeated root
in that field. A nonconstant factor whose square divides the cubic must be linear. -/
private lemma repeated (P : Cubic F) (ha : P.a ≠ 0) (hd : P.discr = 0) :
    ∃ x, P.toPoly.IsRoot x ∧ (derivative P.toPoly).IsRoot x := by
  have hs : ¬Squarefree P.toPoly := by
    intro h
    refine (Cubic.discr_ne_zero_iff_roots_nodup ha (SplittingField.splits P.toPoly)).mpr ?_ hd
    rw [Cubic.map_roots]
    exact nodup_roots (PerfectField.separable_iff_squarefree.mpr h).map
  unfold Squarefree at hs
  push Not at hs
  obtain ⟨g, hg, hu⟩ := hs
  have hp := Cubic.ne_zero_of_a_ne_zero ha
  have hg₀ : g ≠ 0 := left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero hp hg)
  have hdeg : g.natDegree = 1 := by
    have hle := natDegree_le_of_dvd hg hp
    rw [natDegree_mul hg₀ hg₀, Cubic.natDegree_of_a_ne_zero ha] at hle
    have hne : g.natDegree ≠ 0 := by
      intro he
      apply hu
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hg₀, he, Nat.cast_zero]
    omega
  obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq hg₀).mpr hdeg)
  refine ⟨x, hx.dvd (dvd_of_mul_right_dvd hg), hx.dvd ?_⟩
  simpa using pow_sub_one_dvd_derivative_of_pow_dvd (show g ^ 2 ∣ P.toPoly by rwa [sq])

open Polynomial in
private lemma locate_odd (hd : E.Δ = 0) (h2 : (2 : F) ≠ 0) :
    ∃ x y, Hinge (move E x y) := by
  have ha : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  obtain ⟨x, hx, hdx⟩ := repeated E.twoTorsionPolynomial ha
    (by rw [twoTorsionPolynomial_discr, hd, mul_zero])
  -- The value and derivative at x are b₆ and 2 b₄ of the translated curve.
  let y := -(E.a₃ + x * E.a₁) / 2
  have h3 : (move E x y).a₃ = 0 := by
    rw [move_a₃]
    unfold y
    field_simp
    ring
  refine ⟨x, y, h3, ?_, ?_⟩
  · have h4 : (move E x y).b₄ = 0 := by
      simp only [IsRoot, twoTorsionPolynomial, Cubic.toPoly, derivative_add,
        derivative_C_mul_X_pow, derivative_C_mul_X, derivative_C] at hdx
      simp at hdx
      rw [move_b₄]
      apply mul_left_cancel₀ h2
      linear_combination hdx
    simpa [b₄, h3, h2] using h4
  · have h6 : (move E x y).b₆ = 0 := by
      rw [IsRoot, eval_toPoly_twoTorsionPolynomial] at hx
      rw [move_b₆]
      linear_combination hx
    simpa [b₆, h3, ha] using h6

private lemma locate_two [CharP F 2] (hd : E.Δ = 0) : ∃ x y, Hinge (move E x y) := by
  have h2 : (2:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have h3 : (3:F) = 1 := by linear_combination h2
  by_cases h : E.a₁ = 0
  · have ha : E.a₃ = 0 := by simpa [Δ_of_char_two,h] using hd
    have square (a : F) : ∃ z : F, z ^ 2 = a := surjective_frobenius F 2 a
    obtain ⟨x, hx⟩ := square (-E.a₄)
    obtain ⟨y, hy⟩ := square (E.a₆ + x * E.a₄ + x ^ 2 * E.a₂ + x ^ 3)
    exact ⟨x,y,by simp [move_a₃,h,ha,h2],by simp [move_a₄,h,h2,h3,hx],
      by rw [move_a₆,hy,ha,h]; ring⟩
  let x := -E.a₃ / E.a₁
  let y := (E.a₄ + x^2) / E.a₁
  have e₃ : (move E x y).a₃ = 0 := by
    rw [move_a₃,h2]
    unfold x; rw [div_mul_cancel₀ _ h]; ring
  have e₄ : (move E x y).a₄ = 0 := by
    rw [move_a₄,h2,h3]
    unfold y; rw [div_mul_cancel₀ _ h]; ring
  refine ⟨x,y,e₃,e₄,?_⟩
  have hzero : (move E x y).Δ = 0 := (move_Δ ..).trans hd
  simpa [Δ_of_char_two,b₈_of_char_two,e₃,e₄,move_a₁,h] using hzero

/-- Over a perfect field, a translation puts the singular point of a
Weierstrass curve with zero discriminant at the origin. -/
lemma locate (D : WeierstrassCurve F) (hd : D.Δ = 0) :
    ∃ x y, Hinge (move D x y) := by
  by_cases h2 : (2 : F) = 0
  · have : CharP F 2 :=
      (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast h2)
    exact locate_two hd
  exact locate_odd hd h2

end Hinge
end OAI.NumberTheory.RankCircuits.XL.Reef
