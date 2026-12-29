/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.Grid.Clears
public import OAI.NumberTheory.RankCircuits.HPerm

/-! Permutation matrices on internal labels. Match Freeze/Render `pm`
  at standard labels. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA

variable (k : NF) {I : Obj.{0}}

open Classical in
@[internal] def pm (f : HPerm I) : k.mat I I :=
  ★(Matrix.of fun i j => if i = f j then 1 else 0)

theorem pm_apply (f : HPerm I) (i j : I) [Decidable (i=f j)] :
    k.pm f i j = if i = f j then 1 else 0 := by
  split <;> rename_i h <;> standardize with h <;> simp [h]

theorem ok_pm (f : HPerm I) : OK (k.pm f) := by
  standardize
  classical
  exact fun i j => integral_one (ι := I) (K := k.K) i (f j)

variable [h : HFinite I]

theorem ht_pm (f : HPerm I) : ht (k.pm f) = 0 := by
  standardize with h
  classical
  -- Permuting the columns of the identity preserves each absolute row sum.
  rw [← rowHt_one (ι := I) (K := k.K)]
  unfold rowHt
  apply congrArg logMax
  funext z
  exact f.tsum_eq fun j => ‖z.1 ((1 : Matrix I I k.K) z.2 j)‖

theorem clears_pm (f : HPerm I) : Clears (k.pm f) 1 0 := by
  rw [← k.ht_pm f]; have g := k.ok_pm f
  standardize with g; exact g.clear

theorem price_pm (f : HPerm I) : price (k.pm f) = 0 :=
  le_antisymm (k.clears_pm f).price (price_nonneg _)

omit h in
theorem pm_one : k.pm (1 : HPerm I) = 1 := by
  standardize
  rfl

variable {k}

theorem mul_pm_apply (A : k.mat I I) (f : HPerm I) (i j : I) :
    (A * k.pm f) i j = A i (f j) := by
  standardize with h; classical
  let := Fintype.ofFinite I
  simp [Matrix.mul_apply]

theorem pm_mul_apply (f : HPerm I) (A : k.mat I I) (i j : I) :
    (k.pm f * A) (f i) j = A i j := by
  standardize with h; classical
  let := Fintype.ofFinite I
  simp [Matrix.mul_apply]

variable (k)

theorem pm_mul (f g : HPerm I) : k.pm (f*g) = k.pm f * k.pm g := by
  have col := mul_pm_apply (k.pm f) g
  standardize with col
  exact Matrix.ext fun i j => (col i j).symm

theorem full_pm (f : HPerm I) : Full (k.pm f) := by
  standardize with h
  classical
  let := Fintype.ofFinite I
  intro x y hxy
  funext i
  -- The output at f i recovers the input at i.
  simpa [Matrix.mulVec, dotProduct] using congrFun hxy (f i)

end OAI.NumberTheory.RankCircuits.Square.NF
