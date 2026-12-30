/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Square.RowHt

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Square.Uke

open Matrix
variable (K : Type) [Field K] (n : ℕ)

/-- Truncated shift. -/
def switch (k : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i.val = j.val + k then 1 else 0

/-- Right multiplication reads the column at offset `k`, or zero past the last column. -/
private theorem mul_switch_apply [Fintype (Fin n)] (A : Matrix (Fin n) (Fin n) K)
    (k : ℕ) (i j : Fin n) :
    (A * switch K n k) i j = if h : j.val + k < n then A i ⟨_, h⟩ else 0 := by
  rw [mul_apply]
  split
  next h =>
    have entry (a : Fin n) : a.val = j.val + k ↔ a = ⟨_, h⟩ := by
      rw [Fin.ext_iff]
    simp [switch, entry, mul_ite]
  · have outside (a : Fin n) : a.val ≠ j.val + k := by omega
    simp [switch, outside]

theorem switch_mul [Fintype (Fin n)] (k l : ℕ)
    : switch K n k * switch K n l = switch K n (l + k) := by
  ext i j
  rw [mul_switch_apply]
  split
  · simp [switch, Nat.add_assoc]
  · have outside : i.val ≠ j.val + (l + k) := by omega
    simp [switch, outside]

theorem switch_pow [Fintype (Fin n)] [DecidableEq (Fin n)] (k : ℕ)
    : (switch K n 1) ^ k = switch K n k := by
  induction k with
  | zero => ext; simp [switch, one_apply, Fin.ext_iff]
  | succ k ih => rw [pow_succ', ih, switch_mul]

theorem switch_vanish : switch K n n = 0 := by ext; simp [switch]; omega

theorem switch_reverse
    [Fintype (Fin n)] [DecidableEq (Fin n)] (k : ℕ) (i j : Fin n) (h : j.val + k < n)
    : ((switch K n k)ᵀ * switch K n k) i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
  rw [mul_switch_apply, dite_eq_left h]
  simp [switch, one_apply, Fin.ext_iff, eq_comm]

variable [NumberField K]

private theorem guarded
    (A : Matrix (Fin n) (Fin n) K) (p : Fin n → Fin n → Prop)
    (u : ∀ i j l, p i j → p i l → j = l) (r : ∀ i j, A i j = if p i j then 1 else 0)
    : Integral A ∧ rowHt A ≤ 0 := by
  constructor
  · intro i j
    rw [r]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  refine rowHt_le.mpr ⟨le_rfl, fun σ i => ?_⟩
  -- The row sum counts the columns where the entry is one.
  have count : (Finset.univ.filter (p i)).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro j l hj hl
    exact u i j l (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2
  simpa [r, apply_ite] using count

theorem switch_ok (k : ℕ) : Integral (switch K n k) ∧ rowHt (switch K n k) ≤ 0 :=
  guarded K n _ (fun i j => i.val = j.val + k) (by intros; omega) (by intros; simp [switch])

theorem reverse_ok (k : ℕ) : Integral (switch K n k)ᵀ ∧ rowHt (switch K n k)ᵀ ≤ 0 :=
  guarded K n _ (fun i j => j.val = i.val + k) (by intros; omega) (by intros; simp [switch])

end OAI.NumberTheory.RankCircuits.Square.Uke
