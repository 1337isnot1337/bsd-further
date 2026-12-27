/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Torch

/-! Iterating the detector digit permutation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drift
open OAI.NumberTheory.ShaFiniteness Sheet NFlag Arr Gadget

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI] {B : W.Book} [Coh.Book.Enc.Laws B]
    {A : W.C.Ob} {p : Param} {G : Type} {n : ℕ} {c : B.Enc (Word p G n)}
    {x : W.G.Back.NFlag}

/-- The gap between two kicks controls all integer multiples of their difference. -/
theorem drift_mul (hx : x.host = W.H (A * c.box)) (e f : Dir p) (k : ℤ) :
    let y a := ((W.H A).id * W.Harr (c.arrow c (kick G a))).act x
    (y (k • (e - f))).d₁ x ≤ (|k| : ℤ) * (y e).d₁ (y f) := by
  intro y
  have host (a) : (y a).host = W.H (A * c.box) := by unfold y; wt
  have zero : y 0 = x := by
    have eq : kick (B := n) G (0 : Dir p) = Equiv.refl _ := by
      ext <;> simp [kick, shiftVec]
    unfold y
    rwₒ [eq, c.arrow_refl, W.Harr_id, ← Ob.id_mul, act_id]
  -- All adjacent gaps are equal, by translation invariance.
  have step (a : ℤ) :
      (y ((a+1) • (e - f))).d₁ (y (a • (e - f))) = (y e).d₁ (y f) := by
    let b := a • (e - f) - f
    have add (u) : y (u + b) =
        ((W.H A).id * W.Harr (c.arrow c (kick G b))).act (y u) := by
      unfold y
      rwₒ [kick_add, c.arrow_trans c, W.Harr_comp, id_mul_comp, act_comp]
    have iso : ((W.H A).id * W.Harr (c.arrow c (kick G b))).Iso := by wt
    have left : (a+1) • (e - f) = e + b := by rw [add_smul, one_smul]; unfold b; abel
    have right : a • (e - f) = f + b := by unfold b; abel
    rw [left, right, add, add]
    exact iso.push.d₁ (by rw [host]; wt) (by rw [host]; wt)
  induction k using Int.induction_on with
  | zero => simp [zero]
  | succ k ih =>
    refine (d₁_triangle (y := y ((k : ℤ) • (e - f)))
      (by rw [host, host]) (by rw [host, hx])).trans ?_
    rw [step, abs_of_nonneg (by omega : 0 ≤ (k : ℤ) + 1)]
    rw [abs_of_nonneg (Int.natCast_nonneg k)] at ih
    push_cast at ih ⊢
    linarith
  | pred k ih =>
    refine (d₁_triangle (y := y (-(k : ℤ) • (e - f)))
      (by rw [host, host]) (by rw [host, hx])).trans ?_
    have h := step (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [d₁_comm (by rw [host, host]), h, abs_of_nonpos (by omega : -(k : ℤ) - 1 ≤ 0)]
    rw [abs_of_nonpos (by omega : -(k : ℤ) ≤ 0)] at ih
    push_cast at ih ⊢
    linarith

end OAI.NumberTheory.BSD.RADCOM.C14.Drift
