/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import OAI.NumberTheory.RankCircuits.Analytic.HW.Reduction

/-!
# Euler pairs read from residue equations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open WeierstrassCurve Polynomial

section
variable {R S : Type} [CommRing R] [CommRing S]

/-- Tangent cone polynomial detecting split multiplicative reduction. -/
def tangentPoly (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

lemma tangentPoly_map (W : WeierstrassCurve R) (i : R →+* S) :
    tangentPoly (W.map i) = (tangentPoly W).map i := by
  simp [tangentPoly, map_ofNat]

/-- Substituting the transformed slope scales the tangent polynomial by `u⁻⁶`. -/
lemma tangentPoly_comp_change (W : WeierstrassCurve R) (v : VariableChange R) :
    (tangentPoly (v • W)).comp (C (↑v.u⁻¹ : R) * (X - C v.s)) =
      C ((↑v.u⁻¹ : R) ^ 6) * tangentPoly W := by
  simp only [tangentPoly, sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp,
    variableChange_c₄, variableChange_a₁, variableChange_a₂,
    variableChange_b₆, variableChange_b₄, variableChange_b₂]
  simp only [c₄, map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

end

section
variable {k k' : Type} [Field k] [Field k'] (W : WeierstrassCurve k)

lemma tangentPoly_splits_change (v : VariableChange k) :
    (tangentPoly (v • W)).Splits ↔ (tangentPoly W).Splits := by
  have hu : (↑v.u⁻¹ : k) ≠ 0 := (v.u⁻¹).ne_zero
  have hd : (C (↑v.u⁻¹ : k) * (X - C v.s)).natDegree = 1 := by
    rw [natDegree_C_mul hu, natDegree_X_sub_C]
  rw [splits_iff_comp_splits_of_natDegree_eq_one hd, tangentPoly_comp_change]
  exact splits_mul_iff_right (C_ne_zero.mpr (pow_ne_zero _ hu)) (.C _)

open Classical in
/-- Local parameter pair (linear trace, quadratic determinant) for a reduction equation. -/
def redPair : ℤ × ℤ :=
  if W.Δ ≠ 0 then
    ((Nat.card k : ℤ) + 1 - Nat.card W.toAffine.Point, Nat.card k)
  else if W.c₄ ≠ 0 then
    ((if (tangentPoly W).Splits then 1 else -1), 0)
  else
    (0, 0)

lemma redPair_change (v : VariableChange k) :
    redPair (v • W) = redPair W := by
  classical
  have hΔ : (v • W).Δ ≠ 0 ↔ W.Δ ≠ 0 := by simp [variableChange_Δ]
  have hc : (v • W).c₄ ≠ 0 ↔ W.c₄ ≠ 0 := by simp [variableChange_c₄]
  unfold redPair
  simp only [hΔ, hc, tangentPoly_splits_change]
  split
  · rename_i h
    have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩
    rw [Nat.card_congr (Equiv.ofBijective _ (RankCircuits.HW.VC.bij_point W v))]
  · rfl

lemma redPair_equiv (i : k ≃+* k') :
    redPair (W.map i.toRingHom) = redPair W := by
  classical
  have hs : (tangentPoly (W.map i.toRingHom)).Splits ↔ (tangentPoly W).Splits := by
    rw [tangentPoly_map]
    exact ⟨fun h => h.of_splits_map_of_injective i.injective (fun x _ => i.surjective x),
      fun h => h.map _⟩
  unfold redPair
  simp only [hs, map_Δ, map_c₄, ne_eq, map_eq_zero]
  split
  · rw [← RankCircuits.HW.VC.point_card_congr i W, Nat.card_congr i.toEquiv]
  · rfl

end

end OAI.NumberTheory.Transcendence.Modularity.EC
