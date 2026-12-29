/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Analysis.SpecificLimits.Basic
import OAI.NumberTheory.HeckeWeil.G.Separation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-!
We isolate an abstract monoid LP. The monoid will be product of
ready desks up to reindexing. This is how we avoid having to
evaluate credits directly on scaled multi-output recipes.
-/

variable {R : Type*} [AddCommMonoid R]

/-- A nonnegative superadditive credit under ceiling B, tight up to blocking. -/
structure Credit (B m : R → ℝ) : Prop where
  nonneg (x) : 0 ≤ m x
  le (x) : m x ≤ B x
  add (x y) : m x + m y ≤ m (x + y)
  tight (x : R) (ε : ℝ) (hε : 0 < ε)
    : ∃ (n : ℕ) (y : R), 0 < n ∧ B (n • x + y) < n * (m x + ε) + m y

namespace Credit

variable {B m : R → ℝ}

open OAI.NumberTheory.HeckeWeil.G.Separation

/-- Start with zero earnings and maximize the additive relation of affordable
earnings. A failed attempt to earn more than its supremum witnesses tightness. -/
theorem exists_credit (hB : ∀ x, 0 ≤ B x) : ∃ m, Credit B m := by
  let zeroPay := (⊤ : AddSubmonoid R).prod (⊥ : AddSubmonoid ℝ)
  let bad := {p : R × ℝ | B p.1 < p.2}
  have safe : Avoids bad zeroPay := fun p hp => not_lt.mpr ((show p.2 = 0 from hp.2).trans_le (hB _))
  obtain ⟨q, hq, hmax⟩ := extend safe
  let m (x : R) := sSup {t | (x, t) ∈ q}
  have zero (x : R) : (x, (0 : ℝ)) ∈ q := hq ⟨trivial, rfl⟩
  have bound (x) : B x ∈ upperBounds {t | (x, t) ∈ q} :=
    fun _ h => le_of_not_gt (hmax.1 _ h)
  have hi {x t} (h : (x, t) ∈ q) : t ≤ m x := le_csSup ⟨_, bound x⟩ h
  have lo {x t} (h : ∀ s, (x, s) ∈ q → s ≤ t) : m x ≤ t := csSup_le ⟨0, zero x⟩ h
  refine ⟨m, fun x => hi (zero x), fun x => lo fun _ h => bound x h, ?_, ?_⟩
  · intro x y
    refine add_le_of_le_sub_right (lo fun t ht => ?_)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    exact lo fun s hs => le_sub_iff_add_le'.mpr (hi (add_mem ht hs))
  · intro x ε hε
    have hn : (x, m x + ε) ∉ q := fun h => (lt_add_of_pos_right _ hε).not_ge (hi h)
    obtain ⟨n, hp, ⟨y,t⟩, hy, h⟩ := witness hmax hn
    refine ⟨n, y, hp, ?_⟩
    change B (n • x + y) < n • (m x + ε) + t at h
    rw [nsmul_eq_mul] at h
    exact h.trans_le (add_le_add le_rfl (hi hy))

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
