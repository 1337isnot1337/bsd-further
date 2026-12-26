/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Algebra.Order.Star.Real

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Calibration
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.MatrixFrame
import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast Matrix Matrix.Norms.Frobenius

variable {κ : Bool → ℝ} {m : ℕ}

/-- Rank-one matrix; projector if v unit. -/
def outer (v : Half m) : Mat m := Matrix.vecMulVec v v

theorem symm_of_psd {B : Mat m} (h : B.PosSemidef) : B.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using h.1

theorem outer_psd (v : Half m) : (outer v).PosSemidef := by
  simpa only [outer, star_trivial] using Matrix.posSemidef_vecMulVec_self_star v

theorem outer_symm (v : Half m) : (outer v).IsSymm := symm_of_psd (outer_psd _)

theorem outer_norm {v : Half m} (hv : v ⬝ᵥ v = 1) : ‖outer v‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [outer, mat_vec_sq, hv]; norm_num)

theorem outer_self {v : Half m} (hv : v ⬝ᵥ v = 1) : outer v *ᵥ v = v := by
  simp [outer, Matrix.vecMulVec_mulVec, hv]

theorem outer_eigen {B : Mat m} {v : Half m} {t : ℝ} (h : B *ᵥ v = t • v) :
    B * outer v = t • outer v := by
  rw [outer, Matrix.mul_vecMulVec, h, Matrix.smul_vecMulVec]

section

variable {ι : Type*} [Fintype ι]

/-- A fixed order of the increments, used for both spectral and sign directions. -/
def prior (i : ι) := Finset.univ.filter fun j => Fintype.equivFin ι j < Fintype.equivFin ι i

theorem norm_subsum_le (D : ι → Mat m) (s : Finset ι) {R : ℝ} (h : ∀ i, ‖D i‖ ≤ R) :
    ‖∑ i ∈ s, D i‖ ≤ Fintype.card ι * R := by
  calc
    _ ≤ ∑ _i ∈ s, R := norm_sum_le_of_le _ fun i _ => h i
    _ ≤ ∑ _i : ι, R := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => (norm_nonneg _).trans (h i))
    _ = _ := by simp

/-- Telescope an upper bound on the loss at each step of the path. -/
theorem path_bound (B : Mat m) (D : ι → Mat m) (f : Mat m → ℝ) (d : ι → ℝ)
    (step : ∀ i, let X := B + ∑ j ∈ prior i, D j
                 f X ≤ f (X + D i) + d i) :
    f B - f (B + ∑ i, D i) ≤ ∑ i, d i := by
  let e := Fintype.equivFin ι
  let cut n := Finset.univ.filter fun j => (e j).val < n
  let F n := f (B + ∑ j ∈ cut n, D j)
  classical
  calc
    _ = ∑ i : Fin (Fintype.card ι), (F i.val - F (i.val + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun n => F n - F (n + 1)), Finset.sum_range_sub']
      simp [F, cut]
    _ ≤ _ := by
      rw [← e.sum_comp (fun i => F i.val - F (i.val + 1))]
      refine Finset.sum_le_sum fun i _ => ?_
      have hs : cut ((e i).val + 1) = insert i (prior i) := by
        ext j
        simp [cut, prior, le_iff_lt_or_eq, e, or_comm, Fin.val_inj]
      have hi : i ∉ prior i := by simp [prior]
      simp only [F, hs, Finset.sum_insert hi, add_comm (D i), ← add_assoc, sub_le_iff_le_add']
      exact step i

end

/-! ## Geometry of the defect -/

namespace Arena

variable (A : Arena κ) (h : A.Grade)

/-- Excess pairing. -/
def excess (v y : A.U) := A.p h v ⬝ A.p h y - ⟪v,y⟫

theorem excess_symm (v y) : A.excess h v y = A.excess h y v := by
  unfold excess; rw [Room.symm, real_inner_comm]

variable [A.Valid]

@[fun_prop] theorem ple_excess : Pleasant (fun z : A.U × A.U => A.excess h z.1 z.2) := by
  unfold excess; fun_prop

theorem excess_nn (v y) : 0 ≤ A.excess h v y :=
  sub_nonneg.mpr (A.dot_p ..)

theorem excess_smul {t : ℝ} (ht : 0 ≤ t) (v y) : A.excess h v (t • y) = t * A.excess h v y := by
  unfold excess; rw [A.p_scale _ ht, scaleR ht, real_inner_smul_right, mul_sub]

private theorem excess_sector' (v y : A.U) :
    A.excess h (v+y) y ≤ A.excess h v y ∧
      ∀ a : (A.room h).F, A.p h v ⬝ a + A.p h y ⬝ a ≤
        A.p h (v+y) ⬝ a + Real.sqrt (2 * A.excess h v y) * ‖a‖ := by
  have s := (A.room h).sector (A.p h v) (A.p h y) (A.p h (v+y))
  simp only [self, norm_p] at s
  let D := 2 * (A.excess h v y - A.excess h v (v+y) - A.excess h y (v+y))
  have hd :
      ‖v‖ ^ 2 + ‖y‖ ^ 2 + 2 * (A.p h v ⬝ A.p h y) + ‖v+y‖ ^ 2 -
        2 * (A.p h v ⬝ A.p h (v+y) + A.p h y ⬝ A.p h (v+y)) = D := by
    simp only [D,excess, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_comm y v, norm_add_sq_real]
    ring
  rw [hd] at s
  have hv := A.excess_nn h v (v+y)
  constructor
  · rw [excess_symm]
    linarith only [s.1, hv]
  · intro a
    have le : D ≤ 2 * A.excess h v y := by
      linarith [A.excess_nn h y (v+y)]
    exact (s.2 a).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt le) (nn a)))

theorem excess_step {t : ℝ} (ht : 0 ≤ t) (v y) :
    A.excess h (v + t • y) y ≤ A.excess h v y := by
  rcases ht.eq_or_lt with h0|h0
  · simp [← h0]
  · simpa only [A.excess_smul h ht, mul_le_mul_iff_right₀ h0] using
      (A.excess_sector' h v (t • y)).1

theorem sector_p (v y : A.U) (a : (A.room h).F) :
    A.p h v ⬝ a + A.p h y ⬝ a ≤
      A.p h (v+y) ⬝ a + Real.sqrt (2 * A.excess h v y) * ‖a‖ :=
  (A.excess_sector' ..).2 a

theorem excess_add (v y z : A.U) :
    A.excess h v z ≤ A.excess h (v+y) z + Real.sqrt (2 * A.excess h v y) * ‖z‖ := by
  have a := A.sector_p h v y (A.p h z)
  rw [norm_p] at a
  rw [excess, excess, inner_add_left]
  linarith only [a, A.dot_p h y z]

end Arena

/-! ## Expected defect -/

namespace Plan

variable {A : Arena κ} {r : ℕ} (p : Plan A r)

def defect (B H : Mat m) :=
  avg (gauss (Col r m)) (fun w => A.excess p.h (design p.cxy w B) (design p.cxy w H))

variable [A.Valid]

theorem defect_ker {v : Half m} (hv : v ⬝ᵥ v = 1) {B : Mat m}
    (hs : B.IsSymm) (hb : B *ᵥ v = 0) :
    p.defect B (outer v) ≤ Real.sqrt (‖B‖ ^ 2 * p.S) * p.width := by
  let f (x : A.U) (z : Param r) := A.excess p.h x (p.c z)
  have eq (x) : avg (gauss _) (f x) = p.mean x := by
    unfold f
    simp_rw [A.excess_symm p.h x]
    simp only [Arena.excess, avg_pull, p.avg_c, inner_zero_left, sub_zero, mean, pc]
  let μ := gauss (Col r m)
  calc
    _ = avg μ (fun w => f (design p.cxy w B) (eval w (v,v))) := by
      simp only [defect, outer, design_vec, f, Shape.c_xy, μ]
    _ = avg μ (fun w => avg (gauss _) (f (design p.cxy w B))) :=
      avg_design_eval p.cxy hv hs hb (fun x => f x.1 x.2) (by unfold f; fun_prop)
    _ ≤ Real.sqrt (avg μ (fun w => ‖design p.cxy w B‖ ^ 2)) * p.width := by
      refine acs_const μ p.width_nn (fun w => ?_) (by unfold f; fun_prop)
      rw [eq, mul_comm]
      exact p.mean_width _
    _ = _ := by unfold μ; rw [avg_design_sq]; rfl

theorem defect_step {t : ℝ} (ht : 0 ≤ t) (X P : Mat m) :
    p.defect (X + t • P) P ≤ p.defect X P := by
  unfold defect
  refine amono _ fun w => ?_
  rw [map_add, map_smul]
  exact A.excess_step p.h ht _ _

/-- Also works if v has nonnegative eigenvalue. -/
theorem defect_eigen {v : Half m} (hv : v ⬝ᵥ v = 1) {X : Mat m}
    (hs : X.IsSymm) {a : ℝ} (ha : 0 ≤ a) (he : X *ᵥ v = a • v)
    {R : ℝ} (hR : ‖X‖ + a ≤ R) :
    p.defect X (outer v) ≤ Real.sqrt (R ^ 2 * p.S) * p.width := by
  let Y := X - a • outer v
  have hs' : Y.IsSymm := hs.sub ((outer_symm v).smul a)
  have he' : Y *ᵥ v = 0 := by
    rw [show Y = _ - _ from rfl, Matrix.sub_mulVec, he, Matrix.smul_mulVec, outer_self hv, sub_self]
  have hY : ‖Y‖ ≤ R := (norm_sub_le ..).trans (by
    rwa [norm_smul, Real.norm_of_nonneg ha, outer_norm hv, mul_one])
  calc
    _ ≤ p.defect Y (outer v) := by simpa [Y] using p.defect_step ha Y (outer v)
    _ ≤ _ := p.defect_ker hv hs' he'
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) hY 2) p.S_nn)) p.width_nn

theorem defect_add {t : ℝ} (ht : 0 ≤ t) (X Y : Mat m)
    {P : Mat m} (hP : ‖P‖ = 1) :
    p.defect X P ≤ p.defect (X + t • Y) P +
      Real.sqrt (2 * (t * p.defect X Y)) * Real.sqrt p.S := by
  let f (w : Col r m) :=
    Real.sqrt (2 * (t * A.excess p.h (design p.cxy w X) (design p.cxy w Y)))
  have hf : Pleasant f := by unfold f; fun_prop
  let μ := gauss (Col r m)
  have eq : avg μ (fun w => f w ^ 2) = 2 * (t * p.defect X Y) := by
    rw [defect, ← avg_const_mul, ← avg_const_mul]
    exact avg_congr fun _ =>
      Real.sq_sqrt (mul_nonneg (by norm_num) (mul_nonneg ht (A.excess_nn ..)))
  have eq' : avg μ (fun w => ‖design p.cxy w P‖ ^ 2) = p.S := by
    unfold μ; rw [avg_design_sq, hP, one_pow, one_mul]; rfl
  rw [add_comm, ← sub_le_iff_le_add, defect, defect, ← avg_sub, ← eq, ← eq']
  refine acs _ fun w => ?_
  rw [map_add, map_smul, sub_le_iff_le_add, add_comm]
  simpa only [f, A.excess_smul _ ht] using
    A.excess_add p.h (design p.cxy w X) (t • design p.cxy w Y) (design p.cxy w P)

/-- Fixed-size bound. Only its asymptotic smallness matters. -/
def flatCap (m : ℕ) (R : ℝ) :=
  let d := Real.sqrt ((R + m*R + R) ^ 2 * p.S) * p.width
  d + m * (Real.sqrt (2 * (R * d)) * Real.sqrt p.S)

theorem defect_le {v : Half m} (hv : v ⬝ᵥ v = 1) {B : Mat m} (hb : B.PosSemidef)
    {R : ℝ} (hR : ‖B‖ ≤ R) :
    p.defect B (outer v) ≤ p.flatCap m R := by
  let d := Real.sqrt ((R + m*R + R) ^ 2 * p.S) * p.width
  have hd : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) p.width_nn
  have hr : 0 ≤ R := (norm_nonneg _).trans hR
  let c := Real.sqrt (2 * (R * d)) * Real.sqrt p.S
  -- Raising each eigenvalue to R preserves the remaining eigenvectors.
  let w : Fin m → Half m := fun i => (hb.1.eigenvectorBasis i).ofLp
  let a := hb.1.eigenvalues
  have hw (i j) : w i ⬝ᵥ w j = if j = i then 1 else 0 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      using hb.1.eigenvectorBasis.inner_eq_ite j i
  have hu (i) : w i ⬝ᵥ w i = 1 := by simp [hw]
  have he (i) : B *ᵥ w i = a i • w i := hb.1.mulVec_eigenvectorBasis i
  have ha (i) : 0 ≤ a i := hb.eigenvalues_nonneg i
  have har (i) : a i ≤ R := by
    simpa only [outer_eigen (he i), norm_smul, Real.norm_of_nonneg (ha i),
      outer_norm (hu i), mul_one] using (norm_mul_le B (outer (w i))).trans
        (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
  have h1 : (∑ i, outer (w i)) = 1 := by
    refine Eq.trans ?_ (Unitary.coe_mul_star_self hb.1.eigenvectorUnitary)
    ext i j
    simp only [Matrix.sum_apply, outer, Matrix.vecMulVec_apply, Matrix.mul_apply]
    rfl
  -- The endpoint is scalar, so the test vector v is also an eigenvector there.
  let D i := (R - a i) • outer (w i)
  have hD : B + ∑ i, D i = R • 1 := by
    simp only [D, sub_smul, ← outer_eigen (he _), Finset.sum_sub_distrib,
      ← Finset.smul_sum, ← Finset.mul_sum, h1, mul_one]
    abel
  have ht i : 0 ≤ R - a i := sub_nonneg.mpr (har i)
  have hx (s) : ‖B + ∑ i ∈ s, D i‖ ≤ R + m * R := by
    refine (norm_add_le ..).trans (add_le_add hR ?_)
    simpa only [Fintype.card_fin] using norm_subsum_le D s (R := R) fun i => by
      simpa only [D, norm_smul, Real.norm_of_nonneg (ht i), outer_norm (hu i), mul_one]
        using sub_le_self R (ha i)
  have hpath := path_bound B D (fun X => p.defect X (outer v)) (fun _ => c) (by
    intro i X
    have hs : X.IsSymm := symm_of_psd <| hb.add <|
      Matrix.posSemidef_sum _ fun j _ => (outer_psd _).smul (ht j)
    have hxw : X *ᵥ w i = a i • w i := by
      rw [show X = B + _ from rfl, Matrix.add_mulVec, he, Matrix.sum_mulVec,
        Finset.sum_eq_zero, add_zero]
      intro j hj
      have hij : i ≠ j := by rintro rfl; simp [prior] at hj
      simp [D, Matrix.smul_mulVec, outer, Matrix.vecMulVec_mulVec, hw, hij]
    have hxi : p.defect X (outer (w i)) ≤ d :=
      p.defect_eigen (hu i) hs (ha i) hxw (add_le_add (hx _) (har i))
    refine (p.defect_add (ht i) X (outer (w i)) (outer_norm hv)).trans (add_le_add le_rfl ?_)
    unfold c
    gcongr Real.sqrt (2 * ?_) * _
    exact mul_le_mul_of_nonneg (sub_le_self R (ha i)) hxi (ht i) hd)
  rw [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpath
  calc
    _ ≤ p.defect (R • 1) (outer v) + m * c := sub_le_iff_le_add'.mp hpath
    _ ≤ d + m * c := by
      have h := hx Finset.univ
      rw [hD] at h
      exact add_le_add (p.defect_eigen hv (Matrix.isSymm_one.smul R) hr
        (by rw [Matrix.smul_mulVec, Matrix.one_mulVec]) (add_le_add h le_rfl)) le_rfl

end Plan

theorem Balanced.flatCap {u : Line} {A : ℕ → Arena κ} [∀ n, (A n).Valid]
    {r : ℕ → ℕ} {p : Plans A r} (b : Balanced u p) (m) (R) :
    u.g (fun n => (p n).flatCap m R) ≺ 1 := by
  gtrop u [b.S, b.width] with [Plan.flatCap]

end OAI.NumberTheory.BSD.RADCOM.Frames
