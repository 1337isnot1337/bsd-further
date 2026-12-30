/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Ukulele.Carry

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Square.Uke

open Real VF.Forge Module
variable {I K : Type} [Field K] [NumberField K] [Fintype I]
local notation "M" => Matrix I I K

def rate (I : Type) (k : Kit K) (r : ℕ) :=
  log (Nat.card I) + (log (finrank ℚ K) + k.cost + log r) + 2

/-- Reduce modulo the radix and replace the radix by `S` on the quotient.
Each step lowers the allowed excess over `rate` by one. -/
theorem digest_for
    [Nonempty I]
    (k : Kit K)
    {r : ℕ} (p : 0 < r) (l : 4 ≤ log r)
    {S : M} (s : Integral S) (f : rowHt S ≤ 0)
    {A : M} (a : Integral A)
    : ∃ T : M, Carries (spring r S) A T ∧ Integral T ∧ rowHt T ≤ rate I k r := by
  obtain ⟨n, bound⟩ := exists_nat_ge (rowHt A - rate I k r)
  induction n generalizing A with
  | zero =>
    refine ⟨A, Carries.refl _ _, a, ?_⟩
    rw [Nat.cast_zero] at bound
    exact sub_nonpos.mp bound
  | succ n ih =>
    obtain ⟨U, V, e, u, v, x, y⟩ := Lump.lump k r p A a
    have step : Carries (spring r S) A (U + S * V) := by
      refine ⟨V, v, ?_⟩
      rw [spring, e, sub_mul, smul_mul_assoc, one_mul]
      abel
    have smaller : rowHt (U + S * V) - rate I k r ≤ n := by
      have add := rowHt_add U (S * V)
      have mul := rowHt_mul S V
      have pos := rowHt_nonneg U
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      unfold rate at bound ⊢
      rw [Nat.cast_succ] at bound
      grind
    obtain ⟨T, c, t, h⟩ := ih (A := U + S * V) (u.add (s.mul v)) smaller
    exact ⟨T, step.trans c, t, h⟩

def digest (k : Kit K) (r : ℕ) (S A : M) : M :=
  Classical.epsilon fun T => Carries (spring r S) A T ∧ Integral T ∧ rowHt T ≤ rate I k r

theorem digest_spec
    [Nonempty I]
    (k : Kit K)
    {r : ℕ} (p : 0 < r) (l : 4 ≤ log r)
    {S : M} (s : Integral S) (f : rowHt S ≤ 0)
    {A : M} (a : Integral A)
    : Carries (spring r S) A (digest k r S A) ∧ Integral (digest k r S A)
      ∧ rowHt (digest k r S A) ≤ rate I k r :=
  Classical.epsilon_spec (digest_for k p l s f a)

/-- Fresh choice respecting support. -/
theorem digest_along
    [Nonempty I]
    (k : Kit K)
    {r : ℕ} (p : 0 < r) (l : 4 ≤ log r)
    {S : M} (s : Integral S) (f : rowHt S ≤ 0)
    {A : M} (a : Integral A)
    (e : I → I → Prop)
    (stable : ∀ i t j, S i t ≠ 0 → (e i j ↔ e t j)) (support : ∀ i j, ¬ e i j → A i j = 0)
    : ∃ T : M,
      Carries (spring r S) A T ∧ Integral T ∧ rowHt T ≤ rate I k r
        ∧ ∀ i j, ¬ e i j → T i j = 0 := by
  obtain ⟨T, ⟨C, c, h⟩, t, u⟩ := digest_for k p l s f a
  let crop (X : M) := Matrix.of fun i j => if e i j then X i j else 0
  have ok {X} (x : Integral X) : Integral (crop X) := by
    intro i j
    simp only [crop, Matrix.of_apply]
    split
    · exact x i j
    · exact isIntegral_zero
  refine ⟨crop T, ⟨crop C, ok c, ?_⟩, ok t, le_trans ?_ u, fun i j h => by simp [crop, h]⟩
  · -- Only the shift can mix rows. Stability lets us crop before or after it.
    have commute : S * crop C = crop (S * C) := by
      ext i j
      simp only [crop, Matrix.of_apply, Matrix.mul_apply, Finset.ite_sum_zero, mul_ite_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases zero : S i t = 0
      · simp [zero]
      · rw [stable i t j zero]
    rw [spring, sub_mul, smul_mul_assoc, one_mul] at h ⊢
    rw [commute]
    ext i j
    by_cases g : e i j
    · simpa [crop, g] using congrArg (fun X : M => X i j) h
    · simp [crop, g, support i j g]
  · refine rowHt_le.mpr
      ⟨rowHt_nonneg _, fun i j => le_trans (Finset.sum_le_sum ?_) (le_rowHt T i j)⟩
    intro t _
    simp only [crop, Matrix.of_apply]
    split <;> simp

end OAI.NumberTheory.RankCircuits.Square.Uke
