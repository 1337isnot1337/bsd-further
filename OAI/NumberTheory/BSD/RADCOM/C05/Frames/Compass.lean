/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Flat
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Hat
import Mathlib.Algebra.Order.Chebyshev

/-!
# Matrix directions from signs

The sign perturbation directions Q are rank-one projectors summing uniformly
to a multiple of I. We need superadditivity when adding all these directions;
we follow one enumeration of the sign cube. Cauchy–Schwarz bounds the
accumulated error by the root mean square of the step errors times
the length of the path.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast Matrix Matrix.Norms.Frobenius Gauss.SignMetric MatMeasure

variable {κ : Bool → ℝ} {m : ℕ}

/-! ## Directions -/

open PermCharge

def signUnit (q : Sign m) := (Real.sqrt m)⁻¹ • signVec q

def dir (q : Sign m) : Mat m := outer (signUnit q)

@[fun_prop] theorem ple_dir : Pleasant (dir (m := m)) := .finite _

theorem signVec_dot (q : Sign m) : signVec q ⬝ᵥ signVec q = m := by
  simp [dotProduct]

theorem signUnit_dot (hm : 0 < m) (q : Sign m) : signUnit q ⬝ᵥ signUnit q = 1 := by
  rw [signUnit, smul_dotProduct, dotProduct_smul, signVec_dot, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

theorem dir_norm (hm : 0 < m) (q : Sign m) : ‖dir q‖ = 1 :=
  outer_norm (signUnit_dot hm q)

theorem dir_psd (q : Sign m) : (dir q).PosSemidef := outer_psd _

theorem dir_symm (q : Sign m) : (dir q).IsSymm := outer_symm _

theorem avg_outer_sign : avg (signLaw m) (fun q => outer (signVec q)) = 1 := by
  ext i j
  calc
    _ = avg (signLaw m) (fun q => outer (signVec q) i j) :=
      (avg_linear _ (Matrix.entryLinearMap ℝ ℝ i j) _).symm
    _ = _ := by rw [Matrix.one_apply]; exact sign_snd ..

theorem dir_outer (q : Sign m) :
    dir q = (m : ℝ)⁻¹ • outer (signVec q) := by
  rw [dir, signUnit, outer, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
    smul_smul, ← sq, inv_pow, Real.sq_sqrt (by positivity)]
  rfl

theorem avg_dir : avg (signLaw m) dir = (m : ℝ)⁻¹ • 1 := by
  rw [avg_congr dir_outer, avg_smul, avg_outer_sign]

namespace Compass

def count (m : ℕ) : ℝ := Fintype.card (Sign m)

def step (m : ℕ) : ℝ := m / count m

def chain (s : Finset (Sign m)) := ∑ q ∈ s, step m • dir q

theorem count_pos : 0 < count m := by unfold count; positivity

theorem step_nn : 0 ≤ step m :=
  div_nonneg (Nat.cast_nonneg _) count_pos.le

theorem avg_sum (F : Sign m → ℝ) :
    m * avg (signLaw m) F = ∑ q, step m * F q := by
  rw [uniform_avg_eq, smul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
  rw [step, count, div_eq_mul_inv]

theorem chain_psd (s : Finset (Sign m)) : (chain s).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => (dir_psd _).smul step_nn

theorem chain_norm (hm : 0 < m) (s : Finset (Sign m)) : ‖chain s‖ ≤ m := by
  refine (norm_subsum_le (fun q => step m • dir q) s (R := step m) fun q => ?_).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg step_nn, dir_norm hm, mul_one]
  · rw [← count, step, mul_div_cancel₀ _ count_pos.ne']

theorem chain_univ (hm : 0 < m) : chain (m := m) Finset.univ = 1 := by
  rw [chain, ← Finset.smul_sum, step, div_eq_mul_inv, mul_smul, count, ← uniform_avg_eq,
    avg_dir, smul_inv_smul₀ (by positivity)]

end Compass

/-! ## Loss -/

open Compass

namespace Arena

variable (A : Arena κ) (h : A.Grade)

/-- Local squared error along a fixed enumeration of the sign cube. -/
def cost (C : Mat m →ₗ[ℝ] A.U) (B : Mat m) (q : Sign m) :=
  2 * (step m * A.excess h (C (B + chain (prior q))) (C (dir q)))

def loss (C : Mat m →ₗ[ℝ] A.U) (B : Mat m) :=
  count m * ∑ q, A.cost h C B q

variable [A.Valid] (C : Mat m →ₗ[ℝ] A.U) (B : Mat m)

theorem cost_nn (q) : 0 ≤ A.cost h C B q :=
  mul_nonneg (by norm_num) (mul_nonneg step_nn (A.excess_nn ..))

theorem loss_nn : 0 ≤ A.loss h C B :=
  mul_nonneg count_pos.le (Finset.sum_nonneg fun q _ => A.cost_nn h C B q)

@[fun_prop] theorem ple_loss : Pleasant (A.loss h C) := by
  unfold loss cost; fun_prop

@[fun_prop] theorem ple_loss_design {r : ℕ} (f : Half r →ₗ[ℝ] Half r →ₗ[ℝ] A.U)
    {X : Type*} [PseudoMetricSpace X] [Zero X]
    {w : X → Col r m} {b : X → Mat m} (hw : Pleasant w) (hb : Pleasant b) :
    Pleasant (fun x => A.loss h (design f (w x)) (b x)) := by
  unfold loss cost; fun_prop

/-- Add all sign directions. -/
theorem add_dirs (hm : 0 < m) (Y : (A.room h).F) :
    A.p h (C B) ⬝ Y + m * avg (signLaw m) (fun q => A.p h (C (dir q)) ⬝ Y) ≤
      A.p h (C (B+1)) ⬝ Y + Real.sqrt (A.loss h C B) * ‖Y‖ := by
  let F X := A.p h (C X) ⬝ Y
  let D (q : Sign m) := step m • dir q
  let e q := Real.sqrt (A.cost h C B q)
  have he : ∑ q, e q ≤ Real.sqrt (A.loss h C B) := by
    refine Real.le_sqrt_of_sq_le ?_
    simpa only [e, Real.sq_sqrt (A.cost_nn ..), Finset.card_univ, loss, count]
      using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := e)
  have ha := path_bound B D F (fun q => e q * ‖Y‖ - step m * F (dir q)) (by
    intro q X
    have hs := A.sector_p h (C X) (C (step m • dir q)) Y
    rw [← map_add, map_smul, A.p_scale _ step_nn, dot_scale _ step_nn,
      A.excess_smul _ step_nn] at hs
    rw [← add_sub_assoc, le_sub_iff_add_le]
    exact hs)
  rw [show ∑ q, D q = 1 from chain_univ hm, Finset.sum_sub_distrib, ← Finset.sum_mul] at ha
  rw [Compass.avg_sum]
  change F B + _ ≤ F (B + 1) + _
  linarith only [ha, mul_le_mul_of_nonneg_right he (nn Y)]

end Arena

/-! ## Expected loss -/

namespace Plan

variable {A : Arena κ} {r : ℕ} (p : Plan A r)

/-- The expected squared error is bounded by 2 m · 2^m times the flatness estimate. -/
def lossCap (m : ℕ) (R : ℝ) :=
  count m * (count m * (2 * (step m * p.flatCap m (R + m))))

theorem avg_loss [A.Valid] (hm : 0 < m)
    {B : Mat m} (hb : B.PosSemidef) {R : ℝ} (hR : ‖B‖ ≤ R) :
    avg (gauss _) (fun w => A.loss p.h (design p.cxy w) B) ≤ p.lossCap m R := by
  simp only [Arena.loss, Arena.cost, avg_pull, lossCap]
  apply mul_le_mul_of_nonneg_left _ count_pos.le
  calc
    _ ≤ ∑ _q : Sign m, 2 * (step m * p.flatCap m (R + m)) := by
      refine Finset.sum_le_sum fun q _ => ?_
      let s := prior q
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (p.defect_le (signUnit_dot hm q) (hb.add (chain_psd s))
          ((norm_add_le ..).trans (add_le_add hR (chain_norm hm s)))) step_nn) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count]

end Plan

theorem Balanced.lossCap {u : Line} {A : ℕ → Arena κ} [∀ n, (A n).Valid]
    {r : ℕ → ℕ} {p : Plans A r} (b : Balanced u p) (m) (R) :
    u.g (fun n => (p n).lossCap m R) ≺ 1 := by
  gtrop u [b.flatCap m (R+m)] with [Plan.lossCap]

/-! ## Bounding the compressed slope: ingredients -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem sign_avg_quad (Q : QuadraticMap ℝ (Half m) E) :
    avg (signLaw m) (fun q => Q (signVec q)) = avg (gauss _) (fun x => Q x) := by
  conv_lhs => arg 2; ext q; rw [quad_pi]
  rw [gauss_quad_pi]
  simp only [avg_pull, sign_snd, ite_smul, one_smul, zero_smul]
  simp [associated_self]

theorem sign_split (Q : QuadraticMap ℝ (Param m) E) :
    avg (signLaw m) (fun q => Q (signDiag q)) +
        avg (signLaw m) (fun q => Q (signVec q, -signVec q)) =
      avg (gauss _) (fun z => Q z) + avg (gauss _) (fun z => Q z) := by
  have h (x y) : Q (x,y) + Q (x,-y) = (Q (x,0) + Q (0,y)) + (Q (x,0) + Q (0,y)) := by
    rw [show (x,y) = (x,0)+(0,y) by simp,
      show (x,-y) = (x,0)-(0,y) by simp, quad_add, quad_sub]
    abel
  have h' :
      avg (signLaw m) (fun q => Q (signVec q,0) + Q (0,signVec q)) =
        avg (gauss _) (fun z => Q z) := by
    rw [avg_add, gauss_quad_prod]
    exact congrArg₂ _ (sign_avg_quad (Q.comp (LinearMap.inl ..)))
      (sign_avg_quad (Q.comp (LinearMap.inr ..)))
  rw [← avg_add, ← h', ← avg_add]
  exact avg_congr fun q => h _ _

end

variable {A : Arena κ}

namespace Shape

variable (w : Shape A m)

/-- Bias test (from the positive-sign diagonal). -/
def bias :=
  avg (signLaw m) (fun q => w.test false (signDiag q)) +
    avg (signLaw m) (fun q => w.test true (signDiag q))

/-- Compatible design. -/
def Compatible (C : Mat m →ₗ[ℝ] A.U) : Prop :=
  ∀ q, C (dir q) = w.c (signDiag q)

theorem Compatible.hatC {w : Shape A m} {C : Mat m →ₗ[ℝ] A.U} (h : w.Compatible C) :
    w.hatC = (m : ℝ)⁻¹ • C 1 := by
  simp only [Shape.hatC, ← h _, avg_pull, avg_dir, map_smul]

end Shape

namespace Plan

variable (p : Plan A m)

def hatCal (i : Bool) :=
  avg (signLaw m) (fun q => dist (p.G i (signDiag q)) (p.pc (signDiag q)) ^ 2)

/-- Penalty for estimating the bias slope. -/
def biasCost (C : Mat m →ₗ[ℝ] A.U) :=
  8 * ((‖C 1‖ ^ 2 + A.loss p.h C 0) / (m : ℝ)^2 + (p.hatCal false + p.hatCal true))

variable [A.Valid]

omit [A.Valid] in
theorem hatCal_nn (i) : 0 ≤ p.hatCal i := unn fun _ => sq_nonneg _

theorem biasCost_nn (C) : 0 ≤ p.biasCost C := by
  have := A.loss_nn p.h C 0
  have := p.hatCal_nn false
  have := p.hatCal_nn true
  unfold biasCost
  positivity

theorem d_bias (hm : 0 < m) {C} (hc : p.Compatible C) (Y : p.R.F) :
    A.d p.h Y p.bias ≤ p.biasCost C + ‖Y‖ ^ 2 / 2 := by
  let a := avg (signLaw m) (fun q => p.pc (signDiag q) ⬝ Y)
  let r := ‖C 1‖
  let s := Real.sqrt (A.loss p.h C 0)
  have h : m * a ≤ (r + s) * ‖Y‖ := by
    have h0 : A.p p.h 0 = 0 := Room.norm_eq_zero.mp (by simp)
    have add := A.add_dirs p.h C 0 hm Y
    simp only [hc _, map_zero, h0, zeroL, zero_add] at add
    apply add.trans
    rw [add_mul, show r = ‖A.p p.h (C 1)‖ by simp [r]]
    exact add_le_add (cs ..) le_rfl
  have h' : 2 * a ≤ 8 * ((r ^ 2 + A.loss p.h C 0) / (m : ℝ)^2) + ‖Y‖^2 / 4 := by
    have ha : a ≤ (r / m + s / m) * ‖Y‖ := by
      rw [← add_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm a]
      exact h
    have hs : s ^ 2 = A.loss p.h C 0 := Real.sq_sqrt (A.loss_nn ..)
    rw [← hs, add_div (r ^ 2), ← div_pow, ← div_pow]
    linarith only [ha, sq_nonneg (r / m - ‖Y‖/8), sq_nonneg (s / m - ‖Y‖/8)]
  have d (i) :
      A.d p.h Y (avg (signLaw m) (fun q => p.test i (signDiag q))) ≤
        a + (8 * p.hatCal i + ‖Y‖^2 / 8) := by
    unfold a hatCal
    rw [← avg_linear, ← avg_const (signLaw m) (‖Y‖^2/8),
      ← avg_const_mul, ← avg_add, ← avg_add]
    refine umono fun q => (A.d_le _ (p.good_test ..) Y).trans ?_
    let x := p.G i (signDiag q)
    let y := p.pc (signDiag q)
    change x ⬝ Y ≤ y ⬝ Y + (8 * dist x y ^ 2 + ‖Y‖ ^ 2 / 8)
    linarith only [Room.diff x y Y, sq_nonneg (dist x y - ‖Y‖/4), sq_nonneg (dist x y)]
  rw [Shape.bias, map_add, biasCost]
  linarith only [d false, d true, h']

end Plan

end OAI.NumberTheory.BSD.RADCOM.Frames
