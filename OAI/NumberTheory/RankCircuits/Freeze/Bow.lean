/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.Fin
public import OAI.NumberTheory.RankCircuits.EC.Job

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

theorem grid_full (x : Grid J.d) : x.val ∈ J.full :=
  J.main_full (E.level_mono J.d_dvd (E.grid_level _ x.prop))

def strain (σ : J.Gal) : AddAut (Grid J.d) where
  toEquiv := (E.auto (J.act σ)).toEquiv.subtypeEquiv (fun _ => (E.auto_grid _).symm)
  map_add' x y := Subtype.ext (map_add (E.auto (J.act σ)) x.val y.val)

theorem coe_strain (σ : J.Gal) (x : Grid J.d) : (J.strain σ x).val = E.auto (J.act σ) x := rfl

@[simp]
theorem strain_one : J.strain 1 = 0 := by
  ext x
  exact J.auto_act_one (J.grid_full x)

theorem strain_mul (σ τ : J.Gal) : J.strain (σ * τ) = J.strain σ + J.strain τ := by
  ext x
  exact J.auto_act_mul σ τ (J.grid_full x)

@[simp]
theorem strain_inv (σ : J.Gal) : J.strain σ⁻¹ = - J.strain σ :=
  eq_neg_of_add_eq_zero_left (by rw [← strain_mul]; simp)

def bow : Bichar (Grid J.d) J.K where
  toFun x y := ⟨_, J.chi_mem (J.d_dvd.trans J.main_dvd) x y⟩
  nz x y h := (Grid.chi J.d).nz x y (congrArg J.incl h)
  left x y z := J.incl.injective ((Grid.chi J.d).left x y z)
  right x y z := J.incl.injective ((Grid.chi J.d).right x y z)

theorem incl_bow (x y : Grid J.d) : J.incl (J.bow x y) = Grid.chi J.d x y := rfl

theorem bow_perfect : J.bow.Perfect where
  self x := J.incl.injective ((Grid.perfect _).self x)
  detect x h := (Grid.perfect _).detect x (fun y => congrArg J.incl (h y))

section

local instance gridModule (n : ℕ) : Module (ZMod n) (Grid n) :=
  AddCommGroup.zmodModule Grid.killed

/-- Transport the standard basis of the pair of residues to the torsion grid. -/
def gridBasis : Module.Basis (Fin 2) (ZMod J.d) (Grid J.d) :=
  (Module.Basis.finTwoProd (ZMod J.d)).map
    (Grid.ofPair.toLinearEquiv (ZMod.map_smul Grid.ofPair))

/-- A basis of the grid. -/
def strut : Fin 2 → Grid J.d := J.gridBasis

/-- An additive endomorphism is linear over the residues, so its two columns determine it. -/
def doStrut : (Grid J.d →+ Grid J.d) ≃+ (Fin 2 → Grid J.d) :=
  (AddMonoidHom.toZModLinearMapEquiv J.d).trans
    (J.gridBasis.constr (ZMod J.d)).symm.toAddEquiv

end

open Classical in
/-- Galois drift at master level. -/
def drift (σ : J.Gal) (P : Pt) : Grid J.d :=
  if h : P ∈ E.level J.d then ⟨_, E.drift_grid (J.act σ) h⟩ else 0

theorem drift_val (σ : J.Gal) {P : Pt} (h : P ∈ E.level J.d)
    : (J.drift σ P).val = E.auto (J.act σ) P - P := by
  rw [drift, dite_eq_left h]

theorem drift_mul (σ τ : J.Gal) {P : Pt} (h : P ∈ E.level J.d)
    : J.drift (σ * τ) P = J.strain σ (J.drift τ P) + J.drift σ P := by
  apply Subtype.ext
  rw [drift_val _ _ h, J.auto_act_mul _ _ (J.main_full (E.level_mono J.d_dvd h))]
  rw [AddSubgroup.coe_add, coe_strain, drift_val _ _ h, drift_val _ _ h, map_sub]
  abel

end OAI.NumberTheory.RankCircuits.EC.Job
