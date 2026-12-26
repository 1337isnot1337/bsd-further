/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Finset
open scoped Classical BigOperators

variable {I J : Type*}

def mark (p : Prop) : ℝ := if p then 1 else 0

lemma mark.one {p} (hp : p) : mark p = 1 := ite_eq_left hp
lemma mark.zero {p} (hp : ¬p) : mark p = 0 := ite_eq_right hp
lemma mark.nn {p} : 0 ≤ mark p := by unfold mark; split <;> simp
lemma mark.le_one {p} : mark p ≤ 1 := by unfold mark; split <;> simp

lemma mark.and (p q : Prop) : mark (p ∧ q) = mark p * mark q := by
  by_cases h : p <;> simp [mark, h]

lemma mark.or {p q r : Prop} (h : p → q ∨ r) : mark p ≤ mark q + mark r := by
  unfold mark
  split_ifs <;> first | tauto | norm_num

lemma mark.sum {p : Prop} {s : Finset I} {q : I → Prop}
    (h : p → ∃ i ∈ s, q i) :
    mark p ≤ ∑ i ∈ s, mark (q i) := by
  by_cases hp : p
  · obtain ⟨i, hi, hq⟩ := h hp
    rw [mark.one hp, ← mark.one hq]
    exact single_le_sum (f := fun i ↦ mark (q i)) (fun _ _ ↦ mark.nn) hi
  rw [mark.zero hp]
  exact sum_nonneg fun _ _ ↦ mark.nn

lemma sum_mark (s : Finset I) (p : I → Prop) [DecidablePred p] :
    ∑ i ∈ s, mark (p i) = #({i ∈ s | p i}) := by
  rw [← sum_boole]
  exact sum_congr rfl fun i _ ↦ by by_cases h : p i <;> simp [mark,h]

lemma mark.not (p : Prop) : mark (¬p) = 1 - mark p := by
  by_cases h : p <;> simp [mark,h]

lemma mark.mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  unfold mark
  split_ifs <;> first | tauto | norm_num

/-- A bounded-degree (reflexive symmetric) graph. -/
structure Web (I : Type*) (d : ℕ) where
  nb : I → Finset I
  refl : ∀ i, i ∈ nb i
  symm : ∀ {i j}, j ∈ nb i → i ∈ nb j
  degree : ∀ i, #(nb i) ≤ d

variable {d : ℕ} {τ : ℝ} [Fintype I]

/-- Weak expansion: no large rectangle avoiding edges. -/
def Web.Hits (G : Web I d) (τ : ℝ) : Prop :=
  ∀ (A B : I → Prop), (∀ i j, j ∈ G.nb i → ¬(A i ∧ B j)) → 𝔼 i, 𝔼 j, mark (A i ∧ B j) ≤ τ

variable [Nonempty I]

lemma Web.Hits.bound {G : Web I d} (g : G.Hits τ) (A B : I → Prop) :
    𝔼 i, 𝔼 j, mark (A i ∧ B j) ≤ τ + 𝔼 i, ∑ j ∈ G.nb i, mark (A i ∧ B j) := by
  let bad i := ∃ j ∈ G.nb i, A i ∧ B j
  let ok i := A i ∧ ¬ bad i
  have h := g ok B fun i j hj ⟨⟨hi, h⟩, hb⟩ ↦ h ⟨j, hj, hi, hb⟩
  refine le_trans ?_ (add_le_add h (expect_le_expect fun i _ ↦
    mark.sum (p := bad i) (fun x ↦ x)))
  rw [← expect_add_distrib]
  refine expect_le_expect fun i _ ↦ ?_
  rw [← Fintype.expect_const (ι := I) (mark (bad i)), ← expect_add_distrib]
  refine expect_le_expect fun j _ ↦ mark.or fun ⟨hi, hj⟩ ↦ ?_
  exact or_iff_not_imp_right.mpr fun h ↦ ⟨⟨hi, h⟩, hj⟩

omit [Nonempty I] in
lemma pair_avg [Fintype J] (f : I × J → ℝ) :
    𝔼 x, f x = 𝔼 i, 𝔼 j, f (i,j) := by rw [← univ_product_univ, expect_product]

omit [Nonempty I] in
lemma markov {p : I → Prop} {f : I → ℝ} {x y : ℝ}
    (hx : 0 < x) (hf : ∀ i, 0 ≤ f i) (hp : ∀ i, p i → x ≤ f i)
    (hy : 𝔼 i, f i ≤ x * y) :
    𝔼 i, mark (p i) ≤ y := by
  refine le_of_mul_le_mul_left ?_ hx
  rw [mul_expect]
  refine le_trans (expect_le_expect fun i _ ↦ ?_) hy
  by_cases h : p i
  · simpa [mark.one h] using hp i h
  · simpa [mark.zero h] using hf i

private def miss (A B : Finset I) : Finset (Equiv.Perm I) :=
  {σ : Equiv.Perm I | ∀ i ∈ A, σ i ∉ B}

omit [Nonempty I] in
/-- Switch the image of `i` with a free label. This removes one restriction
on the permutation and leaves the old image as a label outside `B`. -/
private lemma switch_bound (A B : Finset I) {i : I} (hi : i ∉ A) :
    #(miss (insert i A) B) * Fintype.card I ≤ #(miss A B) * #Bᶜ := by
  let swap (x : Equiv.Perm I × I) := (x.1.trans (Equiv.swap (x.1 i) x.2), x.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨σ, j⟩
    simp [swap, Equiv.trans_assoc, Equiv.swap_comm j (σ i)]
  rw [← card_univ, ← card_product, ← card_product]
  refine card_le_card_of_injOn swap ?_ inv.injective.injOn
  rintro ⟨σ, j⟩ h
  have avoid := (mem_filter.mp (mem_product.mp h).1).2
  have safe := avoid i (mem_insert_self ..)
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun k hk ↦ ?_⟩, mem_compl.mpr safe⟩
  have ne : σ k ≠ σ i := σ.injective.ne (ne_of_mem_of_not_mem hk hi)
  simp only [swap, Equiv.trans_apply, Equiv.swap_apply_def, ite_eq_right ne]
  split
  · exact safe
  · exact avoid k (mem_insert_of_mem hk)

/-- A uniform permutation misses the rectangle with probability at most
`exp (-|A| |B| / |I|)`. -/
private lemma miss_bound (A B : Finset I) :
    (#(miss A B) : ℝ) ≤
      Real.exp (-(#A * (#B / (Fintype.card I : ℝ)))) * Fintype.card (Equiv.Perm I) := by
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have hb : (#Bᶜ : ℝ) ≤ Real.exp (-(#B / (Fintype.card I : ℝ))) * Fintype.card I := by
    rw [← div_le_iff₀ hn, card_compl, Nat.cast_sub B.card_le_univ, sub_div, div_self hn.ne',
      sub_eq_neg_add]
    exact Real.add_one_le_exp _
  induction A using Finset.induction_on with
  | empty => simp [miss]
  | @insert i A hi ih =>
    apply le_of_mul_le_mul_right _ hn
    refine le_trans (by exact_mod_cast switch_bound A B hi)
      ((mul_le_mul ih hb (by positivity) (by positivity)).trans_eq ?_)
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add,
      Real.exp_add]
    ring

/-- For each fixed large rectangle, fewer than a `4 ^ (-|I|)` fraction
of the lists of `d` permutations miss it. Take the union over all rectangles. -/
private lemma family (hd : Real.log 4 < d * τ) :
    ∃ f : Fin d → Equiv.Perm I, ∀ A B : Finset I,
      (∀ k, f k ∈ miss A B) → #A * (#B / (Fintype.card I : ℝ)) ≤ τ * Fintype.card I := by
  let n := Fintype.card I
  let large : Finset (Finset I × Finset I) :=
    {p | τ * n < #p.1 * (#p.2 / (n : ℝ))}
  let bad (p : Finset I × Finset I) := Fintype.piFinset fun _ : Fin d ↦ miss p.1 p.2
  have few : (#large : ℝ) * Real.exp (-(τ * n)) ^ d < 1 := by
    have h := large.card_le_univ
    rw [Fintype.card_prod, Fintype.card_finset, ← mul_pow] at h
    rw [Real.exp_neg, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    refine lt_of_le_of_lt (by exact_mod_cast h : _ ≤ (4 : ℝ) ^ n) ?_
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      Real.exp_lt_exp, mul_comm τ, mul_left_comm (d : ℝ)]
    exact mul_lt_mul_of_pos_left hd (by unfold n; positivity)
  have hlt : (#(large.biUnion bad) : ℝ) < #(univ : Finset (Fin d → Equiv.Perm I)) := by
    refine ((Nat.cast_le (α := ℝ)).mpr card_biUnion_le).trans_lt ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul large _
      ((Real.exp (-(τ * n)) * Fintype.card (Equiv.Perm I)) ^ d) fun p hp ↦ ?_).trans_lt ?_
    · rw [Fintype.card_piFinset_const, Nat.cast_pow]
      refine pow_le_pow_left₀ (by positivity) ((miss_bound ..).trans ?_) _
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (mem_filter.mp hp).2.le))
        (by positivity)
    · rw [nsmul_eq_mul, mul_pow, ← mul_assoc, card_univ, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow]
      exact mul_lt_of_lt_one_left (by positivity) few
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hlt)
  refine ⟨f, fun A B h ↦ le_of_not_gt fun h' ↦ hf ?_⟩
  exact mem_biUnion.mpr ⟨(A, B), mem_filter.mpr ⟨mem_univ _, h'⟩, Fintype.mem_piFinset.mpr h⟩

/-- Use each permutation and its inverse as neighbors. Every vertex has
degree at most `2 * d + 1` before testing any rectangles. -/
theorem Web.exists_hits_degree (hd : Real.log 4 < d * τ) : ∃ G : Web I (2 * d + 1), G.Hits τ := by
  obtain ⟨f, hf⟩ := family (I := I) hd
  let G : Web I (2 * d + 1) := {
    nb i := insert i (univ.image (fun k ↦ f k i) ∪ univ.image (fun k ↦ (f k).symm i))
    refl _ := mem_insert_self ..
    symm := by
      intro i j
      simp [Equiv.eq_symm_apply, eq_comm, or_comm]
    degree i := by
      refine (card_insert_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans ?_) _)
      rw [two_mul]
      exact Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp))
  }
  refine ⟨G, fun A B h ↦ ?_⟩
  have no k : f k ∈ miss (univ.filter A) (univ.filter B) := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi hj ↦ ?_⟩
    exact h i (f k i)
      (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ k))))
      ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
  simp_rw [mark.and, ← mul_expect, ← expect_mul, Fintype.expect_eq_sum_div_card, sum_mark]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact hf _ _ no

/-- Arbitrarily large weak expanders of uniformly bounded degree. -/
theorem Web.exists_hits (hτ : 0 < τ)
    : ∃ d, ∀ (I : Type*) [Fintype I] [Nonempty I], ∃ G : Web I d, G.Hits τ := by
  obtain ⟨d, hd⟩ := exists_nat_gt (Real.log 4 / τ)
  exact ⟨2 * d + 1, fun _ _ _ ↦ Web.exists_hits_degree ((div_lt_iff₀ hτ).mp hd)⟩

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
