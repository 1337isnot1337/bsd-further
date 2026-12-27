/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.SignAction
public import OAI.NumberTheory.BSD.RADCOM.C02.SepMix
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Signs
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat
public import OAI.NumberTheory.BSD.RADCOM.C02.SepGrid

/-!
# Mixer displacement on repeats of flags
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations
open scoped BigOperators
open Real PermCharge

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.RADCOM.Sep Sheet

variable {D k : ℕ}

variable {C : Sheet} [C.Linear ℚ] (A : C.Ob)

def blockMatrix (f : Mixer k D) (i j : Fin k) : Matrix (Fin D) (Fin D) ℚ :=
  Matrix.of fun a b => f (Pi.single (j,b) 1) (i,a)

theorem rowMix_eq (f : Mixer k D) :
    rowMix A f = (rows A k D).mat (rows A k D) fun i j => A.mtrx (blockMatrix f i j) := by
  unfold rowMix
  simp only [Arr.qsmul_rat, Arr.smul_id]
  rfl

theorem rowMix_signs (a : Fin k → Fin D → ZMod 2) :
    rowMix A (signsMixer a) =
      (rows A k D).diag (rows A k D) fun i => (row A D).diagSign (a i) := by
  rw [rowMix_eq, Stack.diag_eq_mat _ _ (fun i => (row A D).diagSign_on (a i))]
  refine congrArg _ (funext fun i => funext fun j => ?_)
  by_cases e : i = j
  · have eq : blockMatrix (signsMixer a) i j = Matrix.diagonal (phase ∘ a i) := by
      subst j
      ext l r
      change phase _ * _ = _
      simp [Pi.single_apply, Matrix.diagonal_apply, mul_ite]
    rw [ite_eq_left e, eq, Ob.mtrx_diagonal]
    unfold Stack.diagSign
    refine congrArg _ (funext fun l => ?_)
    by_cases t : a i l = 0 <;> simp [phase, t, row]
  · have eq : blockMatrix (signsMixer a) i j = 0 := by
      ext l r
      change phase _ * _ = 0
      simp [e]
    rw [ite_eq_right e, eq, Ob.mtrx_zero]
    rfl

variable [C.Length] [C.Complete]

omit [C.Linear ℚ] in
theorem distSq_atCut {p : ℕ} {Y : C.Ob} {y z : Y.Flag}
    (hy : (grid p).Supports y) (hz : (grid p).Supports z) :
    distSq (mesh p)
      (fun i : Fin (grid p).n => y.atCut (grid p i.succ))
      (fun i => z.atCut (grid p i.succ)) = dist y z ^ 2 := by
  rw [← distSq_sample (grid_jump _) hy hz]
  unfold distSq
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rfl

theorem catDispl_signs (r : Request) {x : (row A r.D).total.Flag}
    (hx : (grid r.p).Supports x) (a : Fin k → Fin r.D → ZMod 2) :
    (catDispl r A (fun i => x.atCut (grid r.p i.succ)) k (signsMixer a) / 40) ^ 2 =
      (𝔼 i, (row A r.D).dispSign (dil (1 / 40) x) (a i) ^ 2) / r.D := by
  let S := row A r.D
  let T := rows A k r.D
  let u := T.boxFlag fun _ => x
  let v := T.boxFlag fun i => S.signFlag (a i) x
  have lower (t) : u.atCut t = rowRepeat A k r.D (x.atCut t) := T.atCut_boxFlag ..
  have upper (t) : v.atCut t = (rowMix A (signsMixer a)).map (u.atCut t) := by
    rw [rowMix_signs, lower, rowRepeat, Stack.map_diag_box _ _ (fun i => S.diagSign_on (a i))]
    unfold v
    rw [Stack.atCut_boxFlag]
    exact congrArg _ (funext fun i => (S.via_signFlag (a i)).cut x t)
  have hu : (grid r.p).Supports u := by
    intro s t e
    apply Subtype.ext
    change u.atCut s = u.atCut t
    rw [lower, lower, show x.atCut s = x.atCut t from congrArg Subtype.val (hx e)]
  have hv : (grid r.p).Supports v := by
    intro s t e
    apply Subtype.ext
    change v.atCut s = v.atCut t
    rw [upper, upper, show u.atCut s = u.atCut t from congrArg Subtype.val (hu e)]
  have eq := distSq_atCut hu hv
  simp only [upper, lower] at eq
  refine Eq.trans (congrArg (fun t : ℝ => (√(t / (k * r.D)) / 40) ^ 2) eq) ?_
  rw [div_pow, sq_sqrt (by positivity)]
  unfold u v
  rw [Stack.dist_boxFlag_sq, Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin]
  have scal (i) : (row A r.D).dispSign (dil (1 / 40) x) (a i) =
      (1 / 40) * dist x (S.signFlag (a i) x) := by
    rw [Stack.dispSign_eq, ((row A r.D).via_signFlag _).map_dil,
      dist_dil (by norm_num : (0 : ℝ) ≤ 1 / 40)]
  simp_rw [scal, mul_pow, ← Finset.mul_sum]
  ring

end OAI.NumberTheory.BSD.RADCOM.Permutations
