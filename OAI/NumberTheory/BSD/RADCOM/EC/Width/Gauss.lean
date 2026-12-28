/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rotation
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace

/-!
# Gaussian action

Proves additivity of the rotation i on the auxiliary elliptic
curve by direct covariance of the Kummer addition relation.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.RootI

open AG AG.Space CategoryTheory Curve

variable {A : Type} [CommRing A] (i : RootI A)

private def turn (P : Kum A) : Kum A := ⟨P.x, -P.u, P.v * i.val⟩

private theorem turn_scale (P : Kum A) (a : A) : turn i (P.scale a) = (turn i P).scale a :=
  Kum.ext rfl (neg_mul _ _).symm (mul_right_comm _ _ _)

private theorem turn_proj (P : aux.Proj A)
    : turn i P.kum = (i.proj P).kum.scale ((Rot.gauss i).factor P ^ 2) := by
  have h : (⟨P.x, P.y, P.z * i.val⟩ : Raw A) = (i.proj P).scale ((Rot.gauss i).factor P) :=
    (Rot.gauss i).spec P
  rw [← Proj.kum_of_raw h, mul_pow, i.sq, mul_neg_one, ← mul_assoc]
  rfl

private theorem col_turn (P Q : Kum A) (j : Bool)
    : aux.colK (i.turn P) (i.turn Q) j = (i.turn (aux.colK P Q j)).scale (if j then -1 else 1) := by
  -- The product of the two v coordinates changes sign. In each column
  -- the remaining equalities follow by expanding the polynomials.
  have hv : P.v * i.val * (Q.v * i.val) = -(P.v * Q.v) := by
    rw [mul_mul_mul_comm, i.mul_self, mul_neg_one]
  cases j
  all_goals apply Kum.ext
  all_goals simp [aux, colK, Kum.col, turn, hv, Kum.g, Kum.h, Kum.r, Kum.w₁, Kum.w₂]
  all_goals ring

private theorem addRel_turn {P Q T : aux.Proj A} (h : P.AddRel Q T)
    : (i.proj P).AddRel (i.proj Q) (i.proj T) := by
  intro j
  obtain ⟨a, ha⟩ := h j
  change aux.colK P.kum Q.kum j = T.kum.scale a at ha
  have e := col_turn i P.kum Q.kum j
  rw [turn_proj, turn_proj, ha, turn_scale, turn_proj, Kum.scale_scale, Kum.scale_scale] at e
  -- Each column is quadratic in each Kummer input. The normalization
  -- factors thus enter to the fourth power and disappear.
  rw [colK, Kum.col_scale, ← pow_mul, ← pow_mul, show 2 * 2 = 4 from rfl,
    Rot.factor_pow_four, Rot.factor_pow_four, one_mul, Kum.scale_one] at e
  exact ⟨_, e⟩

@[expose] public section

section
variable [aux.Smooth A]

@[simp]
theorem proj_add [IsLocalRing A] (P Q : aux.Proj A) : i.proj (P + Q) = i.proj P + i.proj Q :=
  (addRel_turn i (P.addRel Q)).eq_add

theorem additive : i.hom.Additive := fun R P Q => proj_add (i.map (algebraMap A R)) P Q

@[simp]
theorem hom_hom : i.hom ≫ i.hom = -(𝟙 (aux.X A)) :=
  Hom.ext _ _ fun {R} x => proj_proj (i.map (algebraMap A R)) x

theorem hom_comp_hom {Y : Space A} (f : Y ⟶ aux.X A) : (f ≫ i.hom) ≫ i.hom = -f := by
  simp [Category.assoc]

end

section
variable {F K : Type} [Field F] [aux.Smooth F] [Field K] [aux.Smooth K]
variable (j : RootI F)

/-- Gaussian action in field point coordinates. -/
def point : aux.Point F →+ aux.Point F where
  toFun P := (aux.project F).symm (j.proj P.toProj)
  map_zero' := by simp
  map_add' _ _ := by simp

variable (P : aux.Point F)

@[simp]
theorem toProj_point : (j.point P).toProj = j.proj P.toProj := toProj_project_symm _

@[simp]
theorem neg_point : (-j).point P = -(j.point P) := by
  apply Point.toProj_injective
  simp [Point.toProj_neg]

@[simp]
theorem point_point : j.point (j.point P) = -P := by
  apply Point.toProj_injective
  simp [Point.toProj_neg]

theorem map_point (f : F →+* K) : aux.map f (j.point P) = (j.map f).point (aux.map f P) := by
  apply Point.toProj_injective
  simp [map_proj]

theorem points_point : aux.points F (j.point P) = aux.points F P ≫ j.hom := by
  apply Hom.ext
  intro R x
  simp [points_apply, map_proj]

end

end
end OAI.NumberTheory.BSD.RADCOM.RootI
