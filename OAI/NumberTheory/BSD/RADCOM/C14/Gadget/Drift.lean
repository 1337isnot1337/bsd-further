/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Torch

/-! Iterating the detector digit permutation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drift
open OAI.NumberTheory.ShaFiniteness Sheet NFlag Arr Gadget

variable {W : Coh} [W.Metric] [W.Strict] {B : W.Book}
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
  -- Translation by -v identifies the gap with that of the difference from zero.
  have gap (u v : Dir p) : (y (u - v)).d₁ x = (y u).d₁ (y v) := by
    let a := (W.H A).id * W.Harr (c.arrow c (kick G (-v)))
    have sub (w) : y (w - v) = a.act (y w) := by
      unfold y a
      rwₒ [sub_eq_add_neg, kick_add, c.arrow_trans c, W.Harr_comp, id_mul_comp, act_comp]
    have iso : a.Iso := by unfold a; wt
    rw [← zero, ← sub_self v, sub, sub]
    exact iso.push.d₁ (by rw [host]; unfold a; wt) (by rw [host]; unfold a; wt)
  have bound (u : Dir p) (m : ℕ) : (y (m • u)).d₁ x ≤ m * (y u).d₁ x := by
    induction m with
    | zero => simp [zero]
    | succ m ih =>
      refine (d₁_triangle (y := y (m • u)) (by rw [host, host]) (by rw [host, hx])).trans ?_
      rw [← gap, succ_nsmul', add_sub_cancel_right, Nat.cast_succ, add_mul, one_mul, add_comm (_*_)]
      exact add_le_add le_rfl ih
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa [gap] using bound (e - f) m
  · rw [neg_smul, ← smul_neg, neg_sub, d₁_comm ((host e).trans (host f).symm)]
    simpa [gap] using bound (f - e) m

end OAI.NumberTheory.BSD.RADCOM.C14.Drift
