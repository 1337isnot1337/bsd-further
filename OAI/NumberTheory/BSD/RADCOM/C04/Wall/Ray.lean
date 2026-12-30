/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Shift

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob
namespace WallRep
variable
  {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen} {A : HMat ℕ} {p q : Wall J}
  {v : QRow ℕ} {a c t : ℝ}

/--
A specific clipped affine length profile with span `a` and slope `c`.
Under locality the slope is automatically nonnegative.
-/
def Profile (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen) (A : HMat ℕ) (v : QRow ℕ) (a c : ℝ)
    : Prop :=
  ∀ t, D.Scalar t → ℓ.obj (W.X (A + t • v.sq)) = c * max (a + t) 0

theorem Profile.len (h : W.Profile D ℓ A v a c) (dc : D.Closed) : ℓ.obj (W.X A) = c * max a 0 := by
  simpa using h _ dc.zero

theorem Profile.nonneg
    (h : W.Profile D ℓ A v a c) (dc : D.Closed) (loc : W.IsLocal D ℓ) (hA : D.Valid A)
    (hv : D.Ray v)
    : 0 ≤ c := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  have s := dc.rat (.natCast n)
  have pos : 0 < max (a + n) 0 := lt_max_of_lt_left (by linarith)
  refine nonneg_of_mul_nonneg_left ?_ pos
  rw [← h _ s]
  exact ℓ.nonneg (loc (dc.step' hA hv s))

theorem Profile.growsAt
    (h : W.Profile D ℓ A v a c) (dc : D.Closed) (loc : W.IsLocal D ℓ) (hA : D.Valid A)
    (hv : D.Ray v)
    : W.GrowsAt D ℓ A v :=
  ⟨_, _, h.nonneg dc loc hA hv, h⟩

theorem Profile.add (h : W.Profile D ℓ A v a c) (dc : D.Closed) (ht : D.Scalar t)
    : W.Profile D ℓ (A + t • v.sq) v (a + t) c := by
  intro x hx
  rw [add_assoc, ← add_smul, h _ (dc.add ht hx), add_assoc]

theorem Profile.sub (h : W.Profile D ℓ A v a c) (dc : D.Closed) (ht : D.Scalar t)
    : W.Profile D ℓ (A - t • v.sq) v (a - t) c := by
  simpa [sub_eq_add_neg] using h.add dc (dc.neg ht)

theorem GrowsAt.profile (h : W.GrowsAt D ℓ A v) : ∃ a c, 0 ≤ c ∧ W.Profile D ℓ A v a c := h

theorem GrowsAt.add (h : W.GrowsAt D ℓ A v) (dc : D.Closed) (ht : D.Scalar t)
    : W.GrowsAt D ℓ (A + t • v.sq) v :=
  let ⟨_, _, hc, g⟩ := h.profile; ⟨_, _, hc, g.add dc ht⟩

theorem GrowsAt.sub (h : W.GrowsAt D ℓ A v) (dc : D.Closed) (ht : D.Scalar t)
    : W.GrowsAt D ℓ (A - t • v.sq) v :=
  let ⟨_, _, hc, g⟩ := h.profile; ⟨_, _, hc, g.sub dc ht⟩

theorem ConstantAt.add (h : W.ConstantAt D ℓ A v) (dc : D.Closed) (ht : D.Scalar t)
    : W.ConstantAt D ℓ (A + t • v.sq) v := by
  intro x hx
  rw [add_assoc, ← add_smul, h _ (dc.add ht hx), h _ ht]

theorem ConstantAt.sub (h : W.ConstantAt D ℓ A v) (dc : D.Closed) (ht : D.Scalar t)
    : W.ConstantAt D ℓ (A - t • v.sq) v := by
  simpa [sub_eq_add_neg] using h.add dc (dc.neg ht)

/-- Locality for rank. -/
theorem isLocal (W : WallRep C J) (D : WallDom) [C.Length] : W.IsLocal D (Length.loc C) :=
  fun _ _ => trivial

end WallRep
end OAI.NumberTheory.BSD.RADCOM
