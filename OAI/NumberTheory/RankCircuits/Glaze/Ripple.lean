/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Glaze.Column
import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real

variable {I K : Type*} [Fintype I] [RCLike K]
variable {A B R : Matrix I I K} {u ε δ : ℝ}

/-- Entrywise noise. -/
def Noise (u : ℝ) (A : Matrix I I K) : Prop := ∀ i j, ‖A i j‖ ≤ exp u

omit [Fintype I] in
private lemma noise_scale : Noise u (exp (-ε) • A) ↔ Noise (ε + u) A := by
  simp only [Noise, Matrix.smul_apply, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  simp only [exp_neg, inv_mul_le_iff₀ (exp_pos ε), exp_add]

lemma rk_add (A B : Matrix I I K) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le ..)).trans
    (Submodule.finrank_add_le_finrank_add_finrank ..)

variable [DecidableEq I]

lemma ripple (up : 0 ≤ u) (d : (Nat.card I : ℝ) ≤ exp u)
    (a : Guard u A) (b : Guard u B) (e : Noise ε (A-B-R))
    (k : ℕ) :
    ∃ R', Noise (ε+k*(u*2+1)) ((A^k)-(B^k)-R') ∧ R'.rank ≤ k * R.rank := by
  -- Normalize the error once. Its entries now have norm at most one,
  -- so the dimension bound gives a row bound even for negative ε.
  have normalized : Noise 0 (exp (-ε) • (A - B - R)) := noise_scale.mpr (by simpa using e)
  have initial : Guard u (exp (-ε) • (A - B - R)) := by
    simpa using Guard.dense normalized le_rfl d
  suffices ∃ T, Guard (k * (u + 1)) (exp (-ε) • (A ^ k - B ^ k - T)) ∧
      T.rank ≤ k * R.rank by
    obtain ⟨T, bound, rank⟩ := this
    have grow : (k : ℝ) * (u + 1) ≤ k * (u * 2 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact ⟨T, noise_scale.mp (bound.mono grow).entry, rank⟩
  induction k with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    rw [pow_zero, pow_zero, sub_self, sub_zero, smul_zero]
    exact Guard.zero
  | succ k ih =>
    obtain ⟨T, bound, r⟩ := ih
    refine ⟨T * B + A ^ k * R, ?_, ?_⟩
    · have step : A ^ k * A - B ^ k * B - (T * B + A ^ k * R) =
          (A ^ k - B ^ k - T) * B + A ^ k * (A - B - R) := by
        simp only [sub_mul, mul_sub]
        abel
      rw [pow_succ, pow_succ, step, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
      apply ((bound.mul b).add ((a.pow k).mul initial)).mono
      rw [Nat.cast_succ, ← le_sub_iff_add_le]
      exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    · rw [Nat.succ_mul]
      exact (rk_add ..).trans (Nat.add_le_add
        ((Matrix.rank_mul_le_left ..).trans r) (Matrix.rank_mul_le_right ..))

lemma lantern_pow {C : Type*} (key : I → C) (up : 1 ≤ u) (d : (Nat.card I : ℝ) ≤ exp u)
    (a : Guard u A) (b : Guard u B) (e : Noise ε (A-B-R)) (en : ε ≤ 0)
    (supp : ∀ i j, key i ≠ key j → B i j = 0)
    (rank : (R.rank : ℝ) ≤ δ * Nat.card I) (k : ℕ) :
    Lantern (20*(k+1)*u) (k*δ) (ε+k*(u*2+1)) (fun i j => key i = key j) (A^k) := by
  obtain ⟨T,n,r⟩ := ripple (by linarith : 0 ≤ u) d a b e k
  have he : (k:ℝ) ≤ k*u := le_mul_of_one_le_right (by positivity) up
  have hz := Nat.cast_nonneg (α := ℝ) k
  have hn : Guard (6 * (k + 1) * u) T := by
    -- Subtract the error from the difference of the two powers.
    have err : Guard (3 * k * u + u) (A ^ k - B ^ k - T) :=
      Guard.dense (fun i j => (n i j).trans (exp_le_exp.mpr (by linarith))) (by positivity) d
    have t := ((a.pow k).sub (b.pow k)).sub err
    rw [sub_sub_cancel, max_self] at t
    apply t.mono
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith)
  -- Powers preserve block triangularity for every partition of the keys into two sets.
  have blocks (f : C → Bool) : B.BlockTriangular (f ∘ key) :=
    fun x y lt => supp x y (ne_of_apply_ne f lt.ne.symm)
  have bs (i j : I) (h : key i ≠ key j) : (B^k) i j = 0 := by
    classical
    apply (blocks (fun c => decide (c = key i))).pow k
    simp [h.symm]
  have r' : (T.rank : ℝ) ≤ k*δ*Nat.card I := by
    refine (Nat.cast_le (α := ℝ) |>.mpr r).trans ?_
    rw [Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left rank hz
  exact (lantern_of_rank (h := 6*(k+1)*u) (by linarith)
    (d.trans (exp_le_exp.mpr (by linarith)))
    ((a.pow k).mono (by linarith)) ((b.pow k).mono (by linarith)) hn.entry bs r' n).mono
    (by linarith) le_rfl le_rfl

end OAI.NumberTheory.RankCircuits.Glaze
