/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.EllipticRank.Housing.Ops
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

variable {d : ℕ} {S : Stock d} {G : S.Table} {u v : S.Scalar}
variable {z x i : S.slot} {y : S.Y}

namespace Stock

private theorem exists_edge {I : Type} (a b : I → ℤ) (h : ∑ᶠ i, a i * b i ≠ 0)
    : ∃ i, a i ≠ 0 ∧ b i ≠ 0 := by
  by_contra k
  have : ∀ i, a i * b i = 0 := fun i => by_contra fun hi => k ⟨i, mul_ne_zero_iff.mp hi⟩
  exact h (by simp [this])

/-- The dot product of two trit vectors is a trit if the first vector has
at most one nonzero entry. -/
private theorem dot_trit {I : Type} (f g : I → ℤ)
    (off : ∀ {i j}, f i ≠ 0 → j ≠ i → f j = 0)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |∑ᶠ i, f i * g i| ≤ 1 := by
  by_cases h : ∑ᶠ i, f i * g i = 0
  · simp [h]
  obtain ⟨i, hi, _⟩ := exists_edge f g h
  rw [finsum_eq_single (fun j => f j * g j) i, abs_mul]
  · exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hf i) (abs_nonneg _) (hg i)
  · intro j hne
    rw [off hi hne, zero_mul]

theorem edge_mul (h : S.mul u v z x ≠ 0) : ∃ i, u z i ≠ 0 ∧ v i x ≠ 0 := exists_edge (u z) (v · x) h

theorem edge_post (h : S.post u G z x y ≠ 0) : ∃ i, u z i ≠ 0 ∧ G i x y ≠ 0 :=
  exists_edge (u z) (G · x y) h

theorem edge_pre (h : S.pre G u z x y ≠ 0) : ∃ i, G z i y ≠ 0 ∧ u i x ≠ 0 :=
  exists_edge (G z · y) (u · x) h
end Stock

namespace Scalar

variable (a : Scalar S u)
include a

theorem place (h : u z x ≠ 0) : S.place z = S.place x := congrArg S.cell (a.color h)

theorem row_zero (h : u z i ≠ 0) (ne : x ≠ i) : u z x = 0 := not_ne_iff.mp fun k => ne (a.row k h)

theorem col_zero (h : u i x ≠ 0) (ne : z ≠ i) : u z x = 0 := not_ne_iff.mp fun k => ne (a.col k h)

theorem mul_left (h : u z i ≠ 0) : S.mul u v z x = u z i * v i x :=
  finsum_eq_single (fun j => u z j * v j x) i fun _ ne => by rw [a.row_zero h ne, zero_mul]

theorem mul_right (h : u i x ≠ 0) : S.mul v u z x = v z i * u i x :=
  finsum_eq_single (fun j => v z j * u j x) i fun _ ne => by rw [a.col_zero h ne, mul_zero]

-- Fixing the fuel label y turns each gate action into ordinary matrix multiplication.
theorem post_apply (h : u z i ≠ 0) : S.post u G z x y = u z i * G i x y :=
  a.mul_left (v := fun i j => G i j y) (x := x) h

theorem pre_apply (h : u i x ≠ 0) : S.pre G u z x y = G z i y * u i x :=
  a.mul_right (v := fun i j => G i j y) (z := z) h

theorem mul (b : Scalar S v) : Scalar S (S.mul u v) where
  trit z x := Stock.dot_trit (u z) (v · x)
    (fun hi ne => a.row_zero hi ne) (a.trit z) (fun i => b.trit i x)
  row h k := by
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    obtain ⟨j, aj, bj⟩ := Stock.edge_mul k
    obtain rfl := a.row ai aj
    exact b.row bi bj
  col h k := by
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    obtain ⟨j, aj, bj⟩ := Stock.edge_mul k
    obtain rfl := b.col bi bj
    exact a.col ai aj
  color h := by
    obtain ⟨i, ai, bi⟩ := Stock.edge_mul h
    exact (a.color ai).trans (b.color bi)

omit a
theorem zero : Scalar S 0 := by constructor <;> simp

theorem identity : Scalar S S.identity where
  trit z x := by by_cases h : z = x <;> simp [Stock.identity, h]
  row h k := by simp [Stock.identity] at h k; exact h.symm.trans k
  col h k := by simp [Stock.identity] at h k; exact h.trans k.symm
  color h := by simp [Stock.identity] at h; rw [h]

end Scalar

namespace Gate

theorem zero : Gate S 0 := by constructor <;> simp

theorem post (g : Gate S G) (a : Scalar S u) : Gate S (S.post u G) where
  trit z x y := Stock.dot_trit (u z) (G · x y)
    (fun hi ne => a.row_zero hi ne) (a.trit z) (fun i => g.trit i x y)
  tags h := by
    obtain ⟨i, ai, gi⟩ := Stock.edge_post h
    rw [a.place ai]
    exact g.tags gi

theorem pre (g : Gate S G) (a : Scalar S u) : Gate S (S.pre G u) where
  trit z x y := by
    simpa only [Stock.pre, mul_comm] using
      Stock.dot_trit (u · x) (G z · y) (fun hi ne => a.col_zero hi ne)
        (fun i => a.trit i x) (fun i => g.trit z i y)
  tags h := by
    obtain ⟨i, gi, ai⟩ := Stock.edge_pre h
    rw [← a.place ai]
    exact g.tags gi

end Gate
end OAI.NumberTheory.EllipticRank.Housing
