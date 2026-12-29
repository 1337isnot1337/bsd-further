/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import OAI.NumberTheory.HeckeWeil.G.Separation
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-!
We isolate an abstract monoid LP. The monoid will be product of
ready desks up to reindexing. This is how we avoid having to
evaluate credits directly on scaled multi-output recipes.
-/

variable {R : Type*} [AddCommMonoid R]

structure Admissible (B m : R → ℝ) : Prop where
  nonneg (x) : 0 ≤ m x
  le (x) : m x ≤ B x
  add (x y) : m x + m y ≤ m (x + y)

/-- A nonnegative superadditive credit under ceiling B, tight up to blocking. -/
structure Credit (B m : R → ℝ) : Prop extends Admissible B m where
  tight (x : R) (ε : ℝ) (hε : 0 < ε)
    : ∃ (n : ℕ) (y : R), 0 < n ∧ B (n • x + y) < n * (m x + ε) + m y

namespace Credit

variable {B m : R → ℝ}

/-! ### Admissible credit from an earning relation

Record an earning of `t` at `x` by the pair `(x, t)`. Earnings add, so we can
maximize the relation under the ceiling before taking any suprema.
-/

open OAI.NumberTheory.HeckeWeil.G
open scoped Pointwise

theorem exists_credit (hB : ∀ x, 0 ≤ B x) : ∃ m, Credit B m := by
  let bad := {z : R × ℝ | B z.1 < z.2}
  let base : AddSubmonoid (R × ℝ) := AddSubmonoid.prod ⊤ ⊥
  have start : Separation.Avoids bad base := by
    intro z hz
    have hz0 : z.2 = 0 := AddSubmonoid.mem_bot.mp (AddSubmonoid.mem_prod.mp hz).2
    exact (hz0.trans_le (hB z.1)).not_gt
  obtain ⟨P, le, maxP⟩ := Separation.extend start
  have zero (x : R) : (x, 0) ∈ P := le (by simp [base, AddSubmonoid.mem_prod])
  let E (x : R) := {t : ℝ | (x, t) ∈ P}
  let m (x : R) := sSup (E x)
  have ne (x) : (E x).Nonempty := ⟨0, zero x⟩
  have ceiling (x) (t) (ht : t ∈ E x) : t ≤ B x := le_of_not_gt (maxP.1 (x, t) ht)
  have bd (x) : BddAbove (E x) := ⟨B x, fun t => ceiling x t⟩
  have earn {x t} (h : (x, t) ∈ P) : t ≤ m x := le_csSup (bd x) h
  refine ⟨m, ⟨fun x => earn (zero x), fun x => csSup_le (ne x) (ceiling x), ?_⟩, ?_⟩
  · intro x y
    unfold m
    rw [← csSup_add (ne x) (bd x) (ne y) (bd y)]
    refine csSup_le_csSup (bd _) ((ne x).add (ne y)) ?_
    rintro _ ⟨t, ht, u, hu, rfl⟩
    exact P.add_mem (show (x, t) ∈ P from ht) (show (y, u) ∈ P from hu)
  · intro x ε hε
    -- An earning above the supremum must exceed the ceiling in some block and context.
    have outside : (x, m x + ε) ∉ P := fun h => (lt_add_of_pos_right _ hε).not_ge (earn h)
    obtain ⟨n, hn, ⟨y, t⟩, hy, over⟩ := Separation.witness maxP outside
    change B (n • x + y) < n • (m x + ε) + t at over
    rw [nsmul_eq_mul] at over
    exact ⟨n, y, hn, over.trans_le (add_le_add le_rfl (earn hy))⟩

theorem nsmul (h : Credit B m) (x : R) (n : ℕ) : n * m x ≤ m (n • x) := by
  induction n with
  | zero => simpa using h.nonneg 0
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    exact (add_le_add ih le_rfl).trans (h.add ..)

/-- Contextual ceiling monotonicity implies credit monotonicity. -/
theorem mono (h : Credit B m) {x y} (hB : ∀ z, B (x + z) ≤ B (y + z)) : m x ≤ m y := by
  have L (n : ℕ) (z : R) : B (n • x + z) ≤ B (n • y + z) := by
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, add_assoc, succ_nsmul, add_assoc]
      refine (ih (x + z)).trans ?_
      rw [add_left_comm, add_left_comm _ y]
      exact hB _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, z, pos, t⟩ := h.tight y ε hε
  exact le_of_mul_le_mul_left
    (le_of_add_le_add_right (a := m z) <| le_trans (add_le_add (h.nsmul x n) le_rfl) <|
      (h.add ..).trans ((h.le _).trans ((L n z).trans t.le)))
    (Nat.cast_pos.mpr pos : (0 : ℝ) < n)

end Credit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
