/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Change notice: use derivation identities on the generators of Poly, and get line restriction by induction. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Poly
import OAI.NumberTheory.ContextComparison
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Scalar restriction

`Poly.line x v p` is the ordinary polynomial `t ↦ p (x + t • v)`.
It exists by induction on `p`, and its values determine it, so restriction is an
algebra map. The directional derivative is its coefficient of degree one, which is
polynomial in `x` by the product rule.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul
namespace Poly

open Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_line (x v : E) (p : Poly E)
    : ∃ P : Polynomial ℝ, ∀ t, P.eval t = p (x + t • v) := by
  induction p using Poly.induction with
  | algebraMap r => exact ⟨C r, by simp⟩
  | lin L => exact ⟨C (L x) + X * C (L v), fun t => by simp [mul_comm t]⟩
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by simp [hP, hQ]⟩
  | mul p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P * Q, by simp [hP, hQ]⟩

/-- The restriction is unique, since a real polynomial is determined by its values. -/
private theorem choose_line_eq {x v : E} {p : Poly E} {P : Polynomial ℝ}
    (h : ∀ t, P.eval t = p (x + t • v)) : (exists_line x v p).choose = P :=
  Polynomial.funext fun t => ((exists_line x v p).choose_spec t).trans (h t).symm

/-- Restriction to a line, `t ↦ p (x + t • v)`. -/
def line (x v : E) : Poly E →ₐ[ℝ] Polynomial ℝ where
  toFun p := (exists_line x v p).choose
  map_one' := choose_line_eq (by simp)
  map_mul' p q := choose_line_eq (by simp [(exists_line x v _).choose_spec])
  map_zero' := choose_line_eq (by simp)
  map_add' p q := choose_line_eq (by simp [(exists_line x v _).choose_spec])
  commutes' r := choose_line_eq (by simp)

variable (x v : E) (p q : Poly E)

@[simp]
theorem eval_line (t : ℝ) : (line x v p).eval t = p (x + t • v) :=
  (exists_line x v p).choose_spec t

/-- A constant difference at unit steps determines the entire difference of the
two restrictions. Natural steps suffice for polynomial interpolation. -/
theorem line_increment_iff (p : Poly E) (v w : E) (b : ℝ) :
    (∀ x, p (x + v) = p (x + w) + b) ↔
      ∀ x, line x v p = line x w p + X * C b := by
  constructor
  · intro step x
    have translate (z : E) : p (v + z) = p (w + z) + b := by
      simpa only [add_comm z] using step z
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_ofPred_eq, eval_line, eval_add, eval_line, eval_mul, eval_X, eval_C]
    have copies := ContextComparison.nsmul_zero_catalyst (fun a d t => p a = p d + t)
      (fun a => (add_zero (p a)).symm) (by
        intro a d e r t h k
        rw [h, k, add_assoc, add_comm t r]) translate n x
    simpa only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, add_comm x] using copies
  · intro h x
    simpa using congrArg (eval (1 : ℝ)) (h x)

@[simp]
theorem coeff_zero_line : (line x v p).coeff 0 = p x := by simp [coeff_zero_eq_eval_zero]

theorem line_const (r : ℝ) : line x v (algebraMap _ _ r) = C r := by
  rw [AlgHom.commutes, algebraMap_eq]

theorem line_lin (L : E →L[ℝ] ℝ) : line x v (lin L) = C (L x) + X * C (L v) := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_add, eval_mul, eval_X, eval_C, eval_C, lin_apply, map_add, map_smul,
    smul_eq_mul]

/-- The coefficient of degree one is polynomial in the base point, by the product rule. -/
private theorem isPoly_coeff_one : IsPoly (fun x => (line x v p).coeff 1) := by
  induction p using Poly.induction with
  | algebraMap r => simpa [line_const, coeff_C] using IsPoly.const (X := E) 0
  | lin L => simpa [line_lin, coeff_C] using IsPoly.const (X := E) (L v)
  | add p q hp hq => simpa using hp.add hq
  | mul p q hp hq => simpa [mul_coeff_one] using (p.isPoly.mul hq).add (hp.mul q.isPoly)

def directionalDerivation (v : E) : Derivation ℝ (Poly E) (Poly E) :=
  Derivation.mk'
    {
      toFun p := (isPoly_coeff_one v p).poly
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp
    }
    fun p q => by
      apply Poly.ext
      intro x
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simp only [smul_eq_mul, add_apply, mul_apply, IsPoly.poly_apply, map_mul, mul_coeff_one,
        coeff_zero_line]
      ring

theorem directionalDerivation_apply : directionalDerivation v p x = (line x v p).coeff 1 :=
  IsPoly.poly_apply ..

@[simp]
theorem directionalDerivation_lin (L : E →L[ℝ] ℝ)
    : directionalDerivation v (lin L) = algebraMap ℝ (Poly E) (L v) :=
  Poly.ext fun x => by simp [directionalDerivation_apply, line_lin, coeff_add, coeff_C]

private theorem derivation_ext
    {D D' : Derivation ℝ (Poly E) (Poly E)} (h : ∀ L : E →L[ℝ] ℝ, D (lin L) = D' (lin L))
    : D = D' :=
  Derivation.ext fun p => by
    induction p using Poly.induction
      <;> simp only [Derivation.map_algebraMap, map_add, Derivation.leibniz, *]

/-- The generator of the differential-operator action in direction `v`. -/
def directional : E →ₗ[ℝ] Module.End ℝ (Poly E) where
  toFun v := (directionalDerivation v).toLinearMap
  map_add' v w :=
    congrArg Derivation.toLinearMap
      (show directionalDerivation (v + w) = directionalDerivation v + directionalDerivation w from
        derivation_ext fun L => by simp)
  map_smul' r v :=
    congrArg Derivation.toLinearMap
      (show directionalDerivation (r • v) = r • directionalDerivation v from
        derivation_ext fun L => by simp [Algebra.smul_def])

theorem directional_eq : directional v = (directionalDerivation v).toLinearMap := by rfl

theorem directional_commute (w : E) : Commute (directional v) (directional w) := by
  have h : ⁅directionalDerivation v, directionalDerivation w⁆ = 0 :=
    derivation_ext fun L => by simp [Derivation.commutator_apply]
  exact sub_eq_zero.mp (congrArg Derivation.toLinearMap h)

end Poly

end OAI.NumberTheory.BSD.RADCOM.Eul
