/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Axis.Matrix
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

def passM (m d : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  pasM m * diagonal (fun i => if i.val < m - d then 1 else 0)

lemma passM_apply (m d : ℕ) (i j : Fin m) :
    passM m d i j = if j.val < m-d then Ring.choose (i:ℤ) j else 0 := by
  rw [passM, mul_diagonal]
  split <;> simp only [mul_one,mul_zero]
  rfl

namespace Port
variable {S A R : Type*} [Ring R] [Fintype S] [Fintype A]
variable {m : ℕ} {x : Port S (Fin m)} {y : Port S A}

omit [Fintype A] in
lemma inf_mulVec_code (x : Port S (Fin m)) (M : Matrix (Fin m) (Fin m) ℤ)
    (v : S → R) (s : S) :
    (icast R (x.infM M) *ᵥ v) s = ∑ j, (M (x.get s) j : R) * v (x.put s j) := by
  have k : icast R (x.infM M) = x.vary (fun _ => icast R M) :=
    (x.vary_map (fun _ => M) (Int.cast (R:=R)) (Int.cast_zero (R := R))).symm
  rw [k,vary_mulVec]
  rfl

/-- On each fiber, the first `m - d` entries of the vector are the Mahler coefficients. -/
private lemma pass_eval (x : Port S (Fin m)) (d : ℕ) (v : S → R) (s : S) (i : Fin m) :
    (icast R (x.infM (passM m d)) *ᵥ v) (x.put s i) =
      ∑ j : Fin (m - d), Ring.choose (i : ℤ) j • v (x.put s (j.castLE (Nat.sub_le m d))) := by
  simp only [inf_mulVec_code, get_put, put_put, passM_apply]
  symm
  refine Fintype.sum_of_injective _ (Fin.castLE_injective (Nat.sub_le m d)) _ _ ?_ ?_
  · intro j hj
    have h : ¬ j.val < m - d := fun hlt => hj ⟨⟨j.val, hlt⟩, rfl⟩
    rw [ite_eq_right h, Int.cast_zero, zero_mul]
  · intro j
    simp only [Fin.val_castLE, ite_eq_left j.isLt, zsmul_eq_mul]

/-- Slide past an orthogonal-axis family which may depend on all spectator
coordinates and be polynomial along x. -/
lemma Orth.interpolate (h : x.Orth y)
    (F : S → ℤ → Matrix A A R) (hF : x.Free F)
    (d : ℕ) (hd : d ≤ m) (hdg : ∀ s, IsMahler (d+1) (F s)) (t : ℤ) :
    (icast R (x.infM (shiftM m t)) * y.vary (fun s => F s (x.get s))) *
        icast R (x.infM (passM m d)) =
      (y.vary (fun s => F s ((x.get s : ℤ)+t)) * icast R (x.infM (shiftM m t))) *
        icast R (x.infM (passM m d)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext s
  simp only [← mulVec_mulVec, inf_mulVec_code (R := R) x (shiftM m t), vary_mulVec,
    hF _ _, get_put, h.free _ _, h.other _ _, h.put, shiftM_apply]
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  -- Both the fiber polynomial and its product with this entry of F interpolate at m nodes.
  simp_rw [pass_eval]
  have hf := isMahler_eval (fun j : Fin (m - d) =>
    v (x.put (y.put s a) (j.castLE (Nat.sub_le m d))))
  have hEntry := (isMahler_matrix _).mp (hdg s) (y.get s) a
  rw [(hf.mono (Nat.sub_le _ _)).interp_mul]
  exact ((hEntry.mul hf).mono (show _ ≤ m by omega)).interp_mul _

lemma interpolate_diag (x : Port S (Fin m)) [DecidableEq S]
    (F : S → ℤ → R) (hF : x.Free F)
    (d : ℕ) (hd : d ≤ m) (hdg : ∀ s, IsMahler (d+1) (F s)) (t : ℤ) :
    (icast R (x.infM (shiftM m t)) * diagonal (fun s => F s (x.get s))) *
        icast R (x.infM (passM m d)) =
      (diagonal (fun s => F s ((x.get s : ℤ)+t)) * icast R (x.infM (shiftM m t))) *
        icast R (x.infM (passM m d)) := by
  simpa only [vary_diagonal] using (x.orth_trivial.interpolate
    (fun s z => diagonal (fun _ => F s z))
    (hF.map (fun f z => diagonal (fun _ : Unit => f z))) d hd
    (fun s => (hdg s).post (fun r => diagonal (fun _ : Unit => r))
      (fun a b => (diagonal_add (fun _ => a) (fun _ => b)).symm)) t)

lemma Orth.interpolate_int (h : x.Orth y) (F : ℤ → Matrix A A ℤ)
    (d : ℕ) (hd : d ≤ m) (hdg : IsMahler (d+1) F) (t : ℤ) :
    (x.infM (shiftM m t) * y.vary (fun s => F (x.get s))) * x.infM (passM m d) =
      (y.vary (fun s => F ((x.get s : ℤ)+t)) * x.infM (shiftM m t)) * x.infM (passM m d) := by
  simpa only [icast_int] using h.interpolate (fun _ => F) (free_const F) d hd (fun _ => hdg) t

end Port
end OAI.NumberTheory.RankCircuits.Pas
