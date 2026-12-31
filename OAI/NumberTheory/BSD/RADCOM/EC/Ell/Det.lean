/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.GroupSpace
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.FormulaField

/-!
# The cubic collinearity determinant
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.Col

open CategoryTheory AG AG.Space

variable {R : Type} [CommRing R] {E : Curve}

theorem cycle (P Q T : E.Proj R) : coeff P Q T = coeff Q T P := by
  unfold coeff det
  abel

theorem diag (P Q : E.Proj R) : coeff P P Q = 0 := by
  unfold coeff det
  ring

theorem sum_zero [IsLocalRing R] [E.Smooth R] (P Q T : E.Proj R) (h : P + Q + T = 0)
    : coeff P Q T = 0 := by
  obtain rfl : T = -(P + Q) := eq_neg_of_add_eq_zero_right h
  obtain ⟨U, hU, hdet⟩ := Proj.exists_addRel_and_det P Q
  rw [← hU.eq_add]
  exact hdet

variable {A : Type} [CommRing A] {Y : Space A} (p q r : Y ⟶ E.X A)

def sectionFn : Y.Fn := fun _ x => coeff (p x) (q x) (r x)

def line : Line Y := 3 • ((E.theta A).pull p + (E.theta A).pull q + (E.theta A).pull r)

theorem member : sectionFn p q r ∈ (line p q r).sects := by
  apply Line.mem_sects_grid.mpr
  intro ι R S g x
  change coeff (p _) (q _) (r _) = _ * _
  rw [p.natural, q.natural, r.natural, line, Line.nsmul_act, Line.add_act, Line.add_act]
  let P := fun i => p (x i)
  let Q := fun i => q (x i)
  let T := fun i => r (x i)
  change det _ _ _
    = (↑(((Proj.gridFactor g P)⁻¹ * (Proj.gridFactor g Q)⁻¹ * (Proj.gridFactor g T)⁻¹) ^ 3) : S)
      * g.toRingHom (det (Proj.rawPi P) (Proj.rawPi Q) (Proj.rawPi T))
  rw [det_map, show (Proj.rawPi P).map g.toRingHom = _ from Proj.grid_spec g P,
    show (Proj.rawPi Q).map g.toRingHom = _ from Proj.grid_spec g Q,
    show (Proj.rawPi T).map g.toRingHom = _ from Proj.grid_spec g T, det_scale, ← mul_inv,
    ← mul_inv, inv_pow, mul_left_comm, ← Units.val_mul, ← Units.val_mul, ← Units.val_pow_eq_pow_val,
    Units.inv_mul, mul_one]

theorem affine_test [IsLocalRing A] (y z : A) (h : E.On 0 y) (k : E.On 1 z)
    : coeff 0 (Proj.affine 0 y h) (Proj.affine 1 z k) = 1 := by
  simp [coeff, det]

end OAI.NumberTheory.BSD.RADCOM.Curve.Col
