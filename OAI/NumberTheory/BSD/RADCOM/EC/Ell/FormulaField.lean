/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Formula
import OAI.NumberTheory.RankCircuits.EC.Standard

/-!
# Verification of the addition relation on fields

For affine points, compare the columns with the chord/tangent law by
polynomial identities using the three intersection abscissae. The same
chord gives the vanishing determinant for the two points and the negative
of their sum.
Primitivity is the familiar nonvanishing of the biquadratic matrix.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable {E : Curve} {F : Type} [Field F]

section Chord

open WeierstrassCurve

open OAI.NumberTheory.RankCircuits.EC

private theorem chord_poly
    {p q r y z m n a b : F} (hp : y ^ 2 = p ^ 3 + a * p + b) (hd : m * (p - q) = y - z)
    (hs : m * (y + z) = p ^ 2 + p * q + q ^ 2 + a) (hm : m ^ 2 = p + q + r) (hy : y = m * p + n)
    : z = m * q + n ∧ a = p * q + (p + q) * r + 2 * m * n ∧ b = n ^ 2 - p * q * r := by
  subst y
  have hz : z = m * q + n := by linear_combination hd
  subst z
  have ha : a = p * q + (p + q) * r + 2 * m * n := by linear_combination (p+q)*hm - hs
  subst a
  refine ⟨rfl, rfl, ?_⟩
  linear_combination p^2 * hm - hp

/-- Chord/tangent parameters (slope, intercept, third abscissa). -/
public theorem chord_exists
    [E.Smooth F] {p y q z : F} (hp : E.On p y) (hq : E.On q z) (hne : ¬(p = q ∧ y = -z))
    : ∃ (m n r w : F) (hr : E.On r w),
      E.affine p y hp + E.affine q z hq = E.affine r w hr ∧ m ^ 2 = p + q + r ∧ y = m * p + n
        ∧ w = -(m * r + n) ∧ z = m * q + n ∧ (E.a : F) = p * q + (p + q) * r + 2 * m * n
        ∧ (E.b : F) = n ^ 2 - p * q * r := by
  classical
  let W := standard E.a E.b F
  have hne' : ¬(p = q ∧ y = W.negY q z) := by rwa [standard.neg_y]
  let m := W.slope p q y z
  let n := y - m * p
  let r := W.addX p q m
  let w := W.addY p q y m
  have hr : E.On r w :=
    (E.equation_iff ..).mp
      (Affine.equation_add ((E.equation_iff ..).mpr hp) ((E.equation_iff ..).mpr hq) hne')
  obtain ⟨hd, hs⟩ := standard.slope (a := E.a) (b := E.b) (x := p) (y := y)
    (u := q) (v := z) hp hq hne'
  have hm : m ^ 2 = p + q + r := by simp [r, W, Affine.addX, standard, shortCurve]
  have hy : y = m * p + n := by unfold n; ring
  refine ⟨m, n, r, w, hr, ?_, hm, hy, ?_, chord_poly hp hd hs hm hy⟩
  · exact Affine.Point.add_some hne'
  · unfold w
    rw [Affine.addY, standard.neg_y, Affine.negAddY]
    change -(m * (r - p) + y) = _
    unfold n
    ring

end Chord

namespace Kum

variable {R : Type} [CommRing R]

-- Largest polynomial check.
private theorem chord_v₁ (p q m n t : R) (hm : m ^ 2 = p + q + t)
    : let a := p * q + (p + q) * t + 2 * m * n
      let b := n ^ 2 - p * q * t
      let T := col a b ⟨p, 1, m * p + n⟩ ⟨q, 1, m * q + n⟩ false
      T.v = -(m * t + n) * T.u ^ 2 := by
  dsimp [col, h, w₁]
  grind only

private theorem chord_rep (p q m n t : R) (hm : m ^ 2 = p + q + t) (i)
    : let a := p * q + (p + q) * t + 2 * m * n
      let b := n ^ 2 - p * q * t
      let T := col a b ⟨p, 1, m * p + n⟩ ⟨q, 1, m * q + n⟩ i
      T.Rep ⟨t, 1, -(m * t + n)⟩ := by
  dsimp only
  refine ⟨(col _ _ _ _ i).u, Kum.ext ?_ (one_mul _).symm ?_⟩
  · cases i
    · dsimp [col, g, h, scale]
      grind only
    · dsimp [col, h, r, scale]
      grind only
  · cases i
    · exact chord_v₁ p q m n t hm
    · dsimp [col, w₂, r, scale]
      grind only

private theorem vertical_rep {p y a b : R} (hp : y ^ 2 = p ^ 3 + a * p + b) (i)
    : (col a b ⟨p, 1, -y⟩ ⟨p, 1, y⟩ i).Rep ⟨1, 0, 0⟩ := by
  refine ⟨(col _ _ _ _ i).x, Kum.ext (one_mul _).symm ?_ ?_⟩
  · cases i
    · dsimp [col, h, scale]; grind only
    · simp [col, r]
  · cases i
    · simp [col, w₁]
    · simp [col, w₂]

end Kum

/-- Collinearity determinant in the cubic coordinates (xz, y, z³). -/
@[expose] public def Col.det {R : Type} [CommRing R] (P Q T : Raw R) : R :=
  P.x * P.z * (Q.y * T.z ^ 3 - Q.z ^ 3 * T.y) + Q.x * Q.z * (T.y * P.z ^ 3 - T.z ^ 3 * P.y)
    + T.x * T.z * (P.y * Q.z ^ 3 - P.z ^ 3 * Q.y)

private theorem Point.add_spec [E.Smooth F] (P Q : E.Point F)
    : P.toProj.AddRel Q.toProj (P + Q).toProj ∧
      Col.det P.toProj.toRaw Q.toProj.toRaw (-(P + Q)).toProj.toRaw = 0 := by
  induction P using E.cases (F := F) with
  | zero =>
    rw [zero_add, toProj_zero]
    refine ⟨Q.toProj.addRel_zero.comm, ?_⟩
    rw [toProj_neg]
    simp [Col.det]
    rw [pow_succ (-Q.toProj).z 2, Proj.z_neg_sq, pow_succ Q.toProj.z 2]
    ring
  | affine p y hp =>
    induction Q using E.cases (F := F) with
    | zero =>
      rw [add_zero, toProj_zero]
      refine ⟨Proj.addRel_zero _, ?_⟩
      rw [neg_affine_eq]
      simp [Col.det]
    | affine q z hq =>
      by_cases he : p = q ∧ y = -z
      · obtain ⟨rfl, rfl⟩ := he
        have hs : E.affine p (-z) hp + E.affine p z hq = 0 := by
          rw [← neg_affine_eq p z hq, neg_add_cancel]
        rw [hs, neg_zero, toProj_zero, toProj_affine, toProj_affine]
        constructor
        · intro i
          rw [Proj.col, Proj.kum_affine, Proj.kum_affine, Proj.kum_zero]
          exact Kum.vertical_rep hq i
        · simp [Col.det]
      obtain ⟨m, n, r, w, hr, hs, hm, hy, hw, hz, ha, hb⟩ := chord_exists hp hq he
      rw [hs, neg_affine_eq]
      simp only [toProj_affine]
      constructor
      · intro i
        rw [Proj.col, Proj.kum_affine, Proj.kum_affine, Proj.kum_affine, colK, hy, hz, hw, ha, hb]
        exact Kum.chord_rep p q m n r hm i
      · simp [Col.det, hy, hz, hw]
        ring

public theorem Point.addRel_toProj [E.Smooth F] (P Q : E.Point F)
    : P.toProj.AddRel Q.toProj (P + Q).toProj :=
  (P.add_spec Q).1

public theorem Point.det_toProj [E.Smooth F] (P Q : E.Point F)
    : Col.det P.toProj.toRaw Q.toProj.toRaw (-(P + Q)).toProj.toRaw = 0 :=
  (P.add_spec Q).2

namespace Kum

open WeierstrassCurve in
private theorem prim_affine [hs : E.Smooth F] (p q y z : F)
    : ∃ i, (col (E.a : F) E.b ⟨p, 1, y⟩ ⟨q, 1, z⟩ i).Prim := by
  by_contra hn
  simp only [prim_iff, isUnit_iff_ne_zero, not_exists, not_or, not_ne_iff] at hn
  obtain ⟨hg, hplus⟩ := hn false
  obtain ⟨hminus, hr⟩ := hn true
  simp [col, r, sub_eq_zero] at hr
  subst q
  -- Vanishing of both columns would give a singular point (p, 0).
  have hf : p ^ 3 + E.a * p + E.b = 0 := by
    apply (hs.two.pow 2).mul_right_eq_zero.mp
    dsimp [col, h] at hplus hminus
    linear_combination hplus + hminus
  have hd : (3 * p ^ 2 + E.a) ^ 2 = 0 := by
    dsimp [col, g] at hg
    linear_combination hg + 8*p*hf
  have hon : E.On p (0 : F) := by simp [On, hf]
  have hns := Affine.equation_iff_nonsingular.mp ((E.equation_iff ..).mpr hon)
  have grad := ((Affine.nonsingular_iff ..).mp hns).2
  simp [weier, integral, toAffine, sq_eq_zero_iff.mp hd] at grad

end Kum

public theorem Proj.col_prim_field [E.Smooth F] (P Q : E.Proj F) : ∃ i, (P.col Q i).Prim := by
  induction P using Proj.cases with
  | zero =>
    obtain ⟨i, hi⟩ := Q.col_prim_zero
    exact ⟨i, by rw [col_comm]; exact hi⟩
  | affine p y hp =>
    induction Q using Proj.cases with
    | zero => apply col_prim_zero
    | affine q z hq =>
      simp only [col, kum_affine, colK]
      exact Kum.prim_affine (E := E) p q y z

end OAI.NumberTheory.BSD.RADCOM.Curve
