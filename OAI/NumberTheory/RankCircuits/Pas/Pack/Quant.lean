/- Modified by the bsd-further project from OpenAI Math, result 386. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Defs

namespace OAI.NumberTheory.RankCircuits.Pas

open scoped BigOperators

variable {A I : Type*} {ε : ℝ}

/-- Use `g` where mask `p` is true; `f` elsewhere. -/
@[expose]
public def splice (p : A → Bool) (f g : A → I) : A → I := fun a => if p a then g a else f a

private lemma mean_close {B : Type*} [Fintype B] [Nonempty B] (f g : B → ℝ)
    (h : ∀ b, |f b - g b| ≤ ε) :
    |(𝔼 b, f b) - 𝔼 b, g b| ≤ ε := by
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le ..).trans (Finset.expect_le Finset.univ_nonempty
    (fun b _ => h b))

open scoped Fin.CommRing

/-- Row after activating the first `k` bits of a cyclic rotation. -/
private def row {n : ℕ} [NeZero n] (e : A ≃ Fin n) (f : A → I) (k : ℕ) (i : Fin n) (a : A) : I :=
  f (e.symm (i + (((e a).val % 2 ^ k : ℕ) : Fin n)))

/-- Activating one bit splices each row with a masked auxiliary row.
The auxiliary rows return up to permutation, so their mean is unchanged. -/
private lemma row_next {n : ℕ} [NeZero n] (e : A ≃ Fin n) (f : A → I) (k : ℕ) :
    ∃ (σ : Equiv.Perm (Fin n)) (p : A → Bool) (h : Fin n → A → I), ∀ i,
      splice p (row e f k i) (h (σ i)) = row e f (k + 1) i ∧
      splice p (h (σ i)) (row e f k i) = h i := by
  let p (a : A) := (e a).val.testBit k
  let h i := splice p f (row e f k i)
  refine ⟨Equiv.addRight ((2 ^ k : ℕ) : Fin n), p, h, fun i => ⟨?_, ?_⟩⟩
  · funext a
    conv_rhs => rw [row, Nat.mod_pow_succ, ← Nat.toNat_testBit]
    cases hb : (e a).val.testBit k
    · simp [splice, h, p, row, hb]
    · simp [splice, h, p, row, hb]
      rw [← add_assoc, add_right_comm i]
  · funext a
    cases hp : p a <;> simp [splice, h, hp]

/-- The support contains the rows at levels `0` through `k` and the auxiliary
rows for the `k` transitions. Each transition costs at most `ε` in the mean
for every valuation satisfying the splice bound on this support. -/
private lemma row_support {n : ℕ} [NeZero n] (e : A ≃ Fin n) (f : A → I) (k : ℕ) :
    ∃ S : Finset (A → I), S.card ≤ (2 * k + 1) * n ∧
      (∀ i, row e f 0 i ∈ S) ∧ (∀ i, row e f k i ∈ S) ∧
      ∀ (F : (A → I) → ℝ) (ε : ℝ),
        (∀ p g h, g ∈ S → h ∈ S → splice p g h ∈ S → splice p h g ∈ S →
          |(F (splice p g h) + F (splice p h g)) - (F g + F h)| ≤ ε) →
        |(𝔼 i, F (row e f k i)) - 𝔼 i, F (row e f 0 i)| ≤ k * ε := by
  classical
  choose σ p h update using row_next e f
  let entry : (Fin (k + 1) ⊕ Fin k) × Fin n → A → I
    | (.inl j, i) => row e f j i
    | (.inr j, i) => h j i
  let S := Finset.univ.image entry
  have mem (x) : entry x ∈ S := Finset.mem_image_of_mem entry (Finset.mem_univ x)
  have rows {j} (hj : j ≤ k) (i) : row e f j i ∈ S :=
    mem (.inl ⟨j, Nat.lt_succ_of_le hj⟩, i)
  have aux {j} (hj : j < k) (i) : h j i ∈ S :=
    mem (.inr ⟨j, hj⟩, i)
  refine ⟨S, ?_, rows (Nat.zero_le k), rows le_rfl, ?_⟩
  · refine (Finset.card_image_le (s := Finset.univ) (f := entry)).trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact Nat.mul_le_mul_right n (by omega)
  intro F ε hu
  let m (j : ℕ) := 𝔼 i, F (row e f j i)
  have step (j : ℕ) (hj : j < k) : |m (j + 1) - m j| ≤ ε := by
    have pair (i) : |(F (row e f (j + 1) i) + F (h j i)) -
        (F (row e f j i) + F (h j (σ j i)))| ≤ ε := by
      obtain ⟨left, right⟩ := update j i
      rw [← left, ← right]
      exact hu (p j) _ _ (rows hj.le i) (aux hj (σ j i))
        (left.symm ▸ rows (Nat.succ_le_of_lt hj) i) (right.symm ▸ aux hj i)
    have avg := mean_close (fun i => F (row e f (j + 1) i) + F (h j i))
      (fun i => F (row e f j i) + F (h j (σ j i))) pair
    have perm : (𝔼 i, F (h j (σ j i))) = 𝔼 i, F (h j i) :=
      Fintype.expect_equiv (σ j) _ _ (fun _ => rfl)
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib, perm, add_sub_add_right_eq_sub] at avg
    exact avg
  change |m k - m 0| ≤ _
  rw [← Finset.sum_range_sub m]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j ∈ Finset.range k, ε :=
      Finset.sum_le_sum fun j hj => step j (Finset.mem_range.mp hj)
    _ = k * ε := by simp

public theorem pack_support [Fintype A] [Nonempty A] (f : A → I)
    : ∃ S : Finset (A → I),
      S.card ≤ 2 * (Fintype.card A + 1) * Fintype.card A + 1 ∧ f ∈ S ∧ (∀ a, (fun _ => f a) ∈ S)
        ∧ ∀ (F : (A → I) → ℝ) (ε : ℝ),
          (∀ σ : Equiv.Perm A, (fun a => f (σ a)) ∈ S → |F (fun a => f (σ a)) - F f| ≤ ε)
            → (∀ p g h,
              g ∈ S → h ∈ S → splice p g h ∈ S → splice p h g ∈ S
                → |(F (splice p g h) + F (splice p h g)) - (F g + F h)| ≤ ε)
            → |F f - 𝔼 a, F (fun _ => f a)| ≤ ((Nat.clog 2 (Fintype.card A) : ℝ) + 1) * ε := by
  classical
  let n := Fintype.card A
  let : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let e : A ≃ Fin n := Fintype.equivFin A
  let k := Nat.clog 2 n
  obtain ⟨S, card, base, rows, bound⟩ := row_support e f k
  have initial (i) : row e f 0 i = fun _ => f (e.symm i) := by
    funext a
    simp [row, Nat.mod_one]
  let rotate (i : Fin n) : Equiv.Perm A := e.trans ((Equiv.addLeft i).trans e.symm)
  have finalRow (i) : row e f k i = fun a => f (rotate i a) := by
    have hk : n ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) _
    funext a
    rw [row, Nat.mod_eq_of_lt ((e a).isLt.trans_le hk), Fin.cast_val_eq_self]
    rfl
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · have kn : k ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    exact card.trans ((Nat.mul_le_mul_right n (show 2 * k + 1 ≤ 2 * (n + 1) by omega)).trans
      (Nat.le_succ _))
  · simpa [finalRow, rotate] using rows 0
  · intro a
    simpa only [initial, e.symm_apply_apply] using base (e a)
  intro F ε hp hu
  have avg := bound F ε hu
  have hz : (𝔼 i, F (row e f 0 i)) = 𝔼 a, F (fun _ => f a) :=
    Fintype.expect_equiv e.symm _ _ (fun i => congrArg F (initial i))
  rw [hz] at avg
  rw [add_mul, one_mul, add_comm _ ε]
  apply (abs_sub_le _ (𝔼 i, F (row e f k i)) _).trans
  apply add_le_add _ avg
  rw [abs_sub_comm, ← Fintype.expect_const (ι := Fin n) (F f)]
  apply mean_close
  intro i
  rw [finalRow]
  exact hp (rotate i) (finalRow i ▸ rows i)

end OAI.NumberTheory.RankCircuits.Pas
