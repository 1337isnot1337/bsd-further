/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Spindle

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Threader

variable {R : Type*} [CommRing R] (s : R →+* R)
abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable (locality : ∀ x y : R, IsUnit (x + y) → IsUnit x ∨ IsUnit y)

include locality in
private theorem polar (A B : Mat R) (t : R) (h : IsUnit (A - t • B).det)
    : IsUnit B.det ∨ ∃ n : ℕ, IsUnit (A + (n:R) • B).det := by
  have e : (A - t • B).det = (1 + t) * A.det + ((t ^ 2 + t) * B.det + (-t) * (A + B).det) := by
    simp [Matrix.det_fin_two]
    ring
  rcases locality _ _ (e ▸ h) with a | a
  · exact .inr ⟨0, by simpa using (IsUnit.mul_iff.mp a).2⟩
  rcases locality _ _ a with b | b
  · exact .inl (IsUnit.mul_iff.mp b).2
  · exact .inr ⟨1, by simpa using (IsUnit.mul_iff.mp b).2⟩

@[expose] def sweep (m : ℕ) (X : ℕ → Mat R) (a : R) := ∑ i ∈ Finset.range m, (s^i) a • X i

variable {d : ℕ}
variable (sep : ∀ i ∈ Set.Ioo 0 d, ∃ t, IsUnit (t - (s ^ i) t))

include sep in
/-- Successively eliminate the last coefficient. Sampling along a line
lifts a unit determinant from the shorter sweep to the longer one. -/
theorem unit_sweep
    (sample : ∀ A B : Mat R, ∀ t : R, IsUnit (A - t • B).det →
      IsUnit B.det ∨ ∃ n : ℕ, IsUnit (A + (n:R) • B).det)
    (m : ℕ) (hm : 0 < m) (hmd : m ≤ d) (X : ℕ → Mat R) (hx : IsUnit (X 0).det)
    : ∃ a, IsUnit (sweep s m X a).det := by
  induction m generalizing X with
  | zero => exact (Nat.lt_irrefl _ hm).elim
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      exact ⟨1, by simpa [sweep]⟩
    have hm : 0 < m := Nat.pos_of_ne_zero h
    obtain ⟨t, ht⟩ := sep m ⟨hm, hmd⟩
    let r := (s ^ m) t
    let Y (i) := ((s ^ i) t - r) • X i
    obtain ⟨a, ha⟩ :=
      ih hm (Nat.le_of_succ_le hmd) Y (by
        dsimp [Y]
        rw [Matrix.det_smul]
        exact (ht.pow _).mul hx)
    have e : sweep s (m + 1) X (a * t) - r • sweep s (m + 1) X a = sweep s m Y a := by
      have z : ∀ i, (s ^ i) (a * t) • X i - r • (s ^ i) a • X i = (s ^ i) a • Y i := by
        intro i
        dsimp only [Y]
        rw [map_mul, smul_comm r, sub_smul, smul_sub, mul_smul]
      unfold sweep
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      simp only [z, Finset.sum_range_succ]
      simp [Y, r]
    rw [← e] at ha
    rcases sample _ _ _ ha with h | ⟨n,h⟩
    · exact ⟨a, h⟩
    · exact ⟨a * t + n * a, by
        simpa only [sweep, map_add, map_mul, map_natCast, add_smul, mul_smul,
          Finset.sum_add_distrib, Finset.smul_sum] using h⟩

/-- A cyclic family of matrices intertwining x with y gives a twisted
intertwiner after averaging against the successive images of any scalar. -/
theorem intertwine_sweep (cyc : ∀ a, (s ^ d) a = a) (x y : GL2 R) (c : ℕ → GL2 R)
    (loop : c d = c 0) (step : ∀ j, x * GL2.map s (c j) = c (j + 1) * y) (a : R) :
    GL2.mat x * s.mapMatrix (sweep s d (fun i => GL2.mat (c i)) a) =
      sweep s d (fun i => GL2.mat (c i)) a * GL2.mat y := by
  let T (i : ℕ) := (s ^ i) a • GL2.mat (c i)
  have shift (i) : GL2.mat x * s.mapMatrix (T i) = T (i + 1) * GL2.mat y := by
    have e : s.mapMatrix (T i) = (s ^ (i+1)) a • GL2.mat (GL2.map s (c i)) := by
      rw [pow_succ', GL2.mat_map]
      ext
      simp [RingHom.mapMatrix_apply, T]
    rw [e, mul_smul_comm, ← map_mul, step, map_mul, ← smul_mul_assoc]
  have wrap : T d = T 0 := by dsimp only [T]; rw [cyc, loop, pow_zero]; rfl
  have sum : ∑ i ∈ Finset.range d, T (i+1) = ∑ i ∈ Finset.range d, T i := by
    apply add_right_cancel (b := T 0)
    rw [← Finset.sum_range_succ', Finset.sum_range_succ, wrap]
  change GL2.mat x * s.mapMatrix (∑ i ∈ Finset.range d, T i) =
    (∑ i ∈ Finset.range d, T i) * GL2.mat y
  rw [map_sum, Finset.mul_sum]
  simp_rw [shift]
  rw [← Finset.sum_mul, sum]

private def traceMat (d : ℕ) (x : GL2 R) := sweep s d (fun i => GL2.mat (bfold (GL2.map s) i x))

include locality sep in
theorem shuttle (dpos : 0 < d) (cyc : ∀ a, (s ^ d) a = a) (bij : Function.Bijective (GL2.map s))
    : Shuttle (GL2.map s) d := by
  intro X nat norm
  let T x := traceMat s d (X x)
  let a x := Classical.epsilon (fun t => IsUnit (T x t).det)
  have det (x) : IsUnit (T x (a x)).det :=
    Classical.epsilon_spec (unit_sweep s sep (polar locality) d dpos le_rfl
      (fun i => GL2.mat (bfold (GL2.map s) i (X x)))
      (by simp [bfold_zero]))
  let Y x := GL2.ofGL ((Matrix.isUnit_iff_isUnit_det _).mpr (det x)).unit
  have out (x) : GL2.mat (Y x) = T x (a x) := GL2.mat_ofGL _
  have sol (x) : X x * GL2.map s (Y x) = Y x := by
    apply GL2.mat_injective
    rw [map_mul, GL2.mat_map, out]
    have h := intertwine_sweep s cyc (X x) 1 (fun j => bfold (GL2.map s) j (X x))
      ((norm x).trans (bfold_zero ..).symm)
      (by intro j; rw [bfold_succ', bfold_map_self, mul_one]) (a x)
    rwa [map_one, mul_one] at h

  refine ⟨Y, ?_, sol⟩
  intro x y w hw
  have inter (t) : GL2.mat w * T x t = T y t * GL2.mat w := by
    unfold T traceMat sweep
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    rw [((nat.fold bij i x y w hw).map GL2.mat).eq]
  have dets (t) : (T x t).det = (T y t).det := by
    have z := congrArg Matrix.det (inter t)
    rw [Matrix.det_mul, Matrix.det_mul, GL2.det_mat, mul_comm _ (T x t).det] at z
    exact (GL2.det w).isUnit.mul_right_cancel z
  have same : a x = a y := by dsimp only [a]; simp only [dets]
  apply GL2.mat_injective
  rw [map_mul, map_mul, out, out, same]
  exact inter _

/--
Uniform upstairs and downstairs elements can be coupled so the
cyclic norm upstairs and ordinary element downstairs agree on trace and
determinant.
-/
theorem loom
    [Finite R]
    (dpos : 0 < d) (cyc : ∀ a, s^[d] a = a)
    (locality : ∀ x y : R, IsUnit (x + y) → IsUnit x ∨ IsUnit y)
    (sep : ∀ i ∈ Set.Ioo 0 d, ∃ t, IsUnit (t - s^[i] t))
    : ∃ π : Equiv.Perm (spool (GL2.map s) × GL2 R), ∀ x,
      traceDet (bfold (GL2.map s) d (π x).2) = traceDet x.1.val := by
  have loop := iterate_glmap_fixed s cyc
  have inj : Function.Injective (GL2.map s) := by
    intro x y h
    rw [← loop x, ← loop y, ← Nat.succ_pred_eq_of_pos dpos, Function.iterate_succ_apply,
      Function.iterate_succ_apply, h]
  have bij := (Finite.injective_iff_bijective).mp inj
  have got :=
    shuttle s locality (d := d) (by simpa only [RingHom.coe_pow]) dpos (by simpa [RingHom.coe_pow])
      bij
  obtain ⟨π, hπ⟩ := spindle _ bij loop got
  exact ⟨π, fun x => by rw [hπ, traceDet_conj]⟩

end Threader

end OAI.NumberTheory.RankCircuits.LT
