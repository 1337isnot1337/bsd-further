/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Bag
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Potential
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

open Real

variable {I : Type} {b t : ℕ}

/-- Rowwise ordered. -/
def Sorted {α : Type} [Preorder α] (x : I × Fin b → α) :=
  ∀ i, Monotone fun j => x (i, j)

/-- Desired mixing statement: sort, fixed reindexing, sort.
Then superimposing a common sorted row with the same overall
distribution gives a very sparse difference. -/
def Mixer (t : ℕ) (σ : Equiv.Perm (I × Fin b)) :=
  ∀ {x y : I × Fin b → Fin t} {u : Fin b → Fin t},
    Sorted x → Sorted y → Monotone u →
    (∀ i, Same (fun j => y (i, j)) (fun j => x (σ (i, j)))) →
    Same y (fun p : I × Fin b => u p.2) →
    pop (fun p => y p ≠ u p.2) ≤ Nat.card (I × Fin b) / t ^ 8

private lemma compare_prefix {p q : Fin b → Prop} (hp : Antitone p) (hq : Antitone q) :
    p ≤ q ∨ q ≤ p :=
  (isLowerSet_setOfPred.mpr hp).total (isLowerSet_setOfPred.mpr hq)

-- Row prefixes form a chain, so their sizes distinguish them.
private def prefixSize (s : LowerSet (Fin b)) : Fin (b + 1) :=
  ⟨(s : Set (Fin b)).ncard, Nat.lt_succ_of_le
    ((Set.ncard_le_card _).trans (Nat.card_fin b).le)⟩

private lemma prefixSize_strictMono : StrictMono (prefixSize (b := b)) :=
  fun _ _ h => Set.ncard_lt_ncard h

/-- Row-prefixes discrepancy vs row unions. -/
private def Cuts (t : ℕ) (σ : Equiv.Perm (I × Fin b)) :=
  ∀ (p : I × Fin b → Prop) (z : I → Prop),
    (∀ i, Antitone (fun j => p (i, j))) →
    gap p (fun ij => z ij.1) σ ≤ Nat.card (I × Fin b) / (2 * (t : ℝ) ^ 9)

variable [Finite I] [Nonempty I]

private lemma cuts_exists (ht : 256 ≤ t) (hb : b = t ^ 32) :
    ∃ σ : Equiv.Perm (I × Fin b), Cuts t σ := by
  have : Nonempty (Fin b) := ⟨⟨0, by oom⟩⟩
  have inj := (prefixSize_strictMono (b := b)).injective
  have : Finite (LowerSet (Fin b)) := Finite.of_injective _ inj
  let K := I → LowerSet (Fin b) × Prop
  have t1 : (256 : ℝ) ≤ t := by exact_mod_cast ht
  have t0 : (0 : ℝ) < t := by linarith
  -- Reserve half of the discrepancy budget for the number of tests.
  have card : (Nat.card K : ℝ) ≤ exp (Nat.card I * ((t : ℝ) ^ 14 / 8)) := by
    rw [exp_nat_mul]
    dsimp [K]
    rw [Nat.card_fun, Nat.card_prod,
      show Nat.card Prop = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_prop], Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity)
    have size := (Nat.card_le_card_of_injective _ inj).trans (Nat.card_fin _).le
    have h : (33 : ℝ) * 8 ≤ t ^ 13 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) t1 13)
    calc
      _ ≤ (t : ℝ) ^ 33 := by
        exact_mod_cast (show Nat.card (LowerSet (Fin b)) * 2 ≤ t ^ 33 by oom)
      _ ≤ exp t ^ 33 := by gcongr; linarith [add_one_le_exp (t : ℝ)]
      _ = exp (33 * t) := by rw [← exp_nat_mul]; norm_num
      _ ≤ _ := by rw [exp_le_exp, pow_succ _ 13]; linarith [mul_le_mul_of_nonneg_right h t0.le]
  -- At slope 1/(2t^9), the quadratic cost is exactly the other half.
  obtain ⟨σ, h⟩ := potential
    (fun k : K => fun ij : I × Fin b => ij.2 ∈ (k ij.1).1)
    (fun k ij => (k ij.1).2) (t := 1 / (2 * (t : ℝ) ^ 9)) (by positivity)
    (div_le_one_of_le₀ (by linarith [show (1 : ℝ) ≤ t ^ 9 from one_le_pow₀ (by linarith)])
      (by positivity)) card
  refine ⟨σ, fun p z hp => ?_⟩
  specialize h (fun i => (⟨_, isLowerSet_setOfPred.mpr (hp i)⟩, z i))
  rw [one_div, inv_mul_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  rw [Nat.card_prod, Nat.card_fin, hb]
  push_cast
  field_simp
  ring

omit [Nonempty I] in
private lemma hamming (x y z : I → Prop) (eq : pop x = pop y)
    (h : ∀ i, (z i → y i → x i) ∧ (¬ z i → x i → y i)) :
    (pop (fun i => x i ≠ y i) : ℝ) =
      2 * ((pop (fun i => x i ∧ z i) : ℝ) - pop (fun i => y i ∧ z i)) := by
  let := Fintype.ofFinite I
  conv => rhs; rw [← sub_zero (2 * _),
    ← show (pop x : ℝ) - pop y = 0 by rw [eq, sub_self]]
  simp only [pop_eq, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  specialize h i
  by_cases a : x i <;> by_cases b : y i <;> by_cases c : z i <;>
    simp [a, b, c] at h ⊢
  norm_num

private lemma prediction (hb : 0 < b) (y : Fin b → Prop) (z : I → Prop) :
    (pop (fun ij : I × Fin b => y ij.2) : ℝ) *
      pop (fun ij : I × Fin b => z ij.1) / Nat.card (I × Fin b) =
      pop (fun ij : I × Fin b => y ij.2 ∧ z ij.1) := by
  have left := pop_prod (fun _ : I => True) y
  simp only [true_and, pop_univ] at left
  rw [left, pop_lift, show pop (fun ij : I × Fin b => y ij.2 ∧ z ij.1) = pop z * pop y from by
    simpa [and_comm] using pop_prod z y, Nat.card_prod, Nat.card_fin]
  have : (0 : ℝ) < Nat.card I := by exact_mod_cast Nat.card_pos
  have : (0 : ℝ) < b := by exact_mod_cast hb
  push_cast
  field_simp

/-- The binary case: discrepancies become Hamming errors.
The row mask `z` indicates rows where set inclusion goes one way;
since prefixes, it goes the other way elsewhere. -/
private lemma binary (hb : 0 < b) {σ : Equiv.Perm (I × Fin b)} (K : Cuts t σ)
    (p q : I × Fin b → Prop) (y : Fin b → Prop)
    (hp : ∀ i, Antitone (fun j => p (i, j))) (hq : ∀ i, Antitone (fun j => q (i, j)))
    (hy : Antitone y)
    (row : ∀ i, Same (fun j => q (i, j)) (fun j => p (σ (i, j))))
    (eq : pop q = pop (fun ij : I × Fin b => y ij.2)) :
    (pop (fun ij => q ij ≠ y ij.2) : ℝ) ≤ 2 * (Nat.card (I × Fin b) / (2 * (t : ℝ) ^ 9)) := by
  let z i := y ≤ fun j => q (i, j)
  have d : pop q = pop p := ((Same.row row).trans (Same.pull _ _)).pop id
  have e : pop (fun ij => q ij ∧ z ij.1) = pop (fun ij => p (σ ij) ∧ z ij.1) :=
    (Same.row (fun i => (row i).map (fun v => v ∧ z i))).pop id
  have h := K p z hp
  rw [gap, ← e, ← d, eq, prediction hb y z] at h
  rw [hamming q (fun ij => y ij.2) (fun ij => z ij.1) eq]
  · exact mul_le_mul_of_nonneg_left h (by norm_num)
  · exact fun ⟨i, j⟩ => ⟨fun h => h j, fun h => (compare_prefix (hq i) hy).resolve_right h j⟩

/-- Existence of a two-sort mixer; union bound over label thresholds. -/
lemma mixer (ht : 256 ≤ t) (hb : b = t ^ 32) :
    ∃ σ : Equiv.Perm (I × Fin b), Mixer t σ := by
  obtain ⟨σ, K⟩ := cuts_exists (I := I) ht hb
  refine ⟨σ, ?_⟩
  intro x y u hx hy hu row eq
  let p (v : Fin t) (ij : I × Fin b) := (y ij ≤ v) ≠ (u ij.2 ≤ v)
  have low : pop (fun ij => y ij ≠ u ij.2) ≤ ∑ v, pop (p v) := by
    apply le_trans _ (pop_ex p)
    refine pop_mono (fun ij h => ?_)
    rcases lt_or_gt_of_ne h with lt | lt
    · exact ⟨y ij, by simp [p, lt]⟩
    · exact ⟨u ij.2, by simp [p, lt]⟩
  have high : ((∑ v, pop (p v) : ℕ) : ℝ) ≤
      ∑ _v : Fin t, 2 * (Nat.card (I × Fin b) / (2 * (t : ℝ) ^ 9)) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    exact binary (by oom) K (fun ij => x ij ≤ v) (fun ij => y ij ≤ v) (fun j => u j ≤ v)
      (fun i _ _ h => le_trans (hx i h))
      (fun i _ _ h => le_trans (hy i h))
      (fun _ _ h => le_trans (hu h))
      (fun i => (row i).map (· ≤ v)) (eq.pop (· ≤ v))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at high
  rw [Nat.le_div_iff_mul_le (by oom)]
  -- The t thresholds and the factor two from Hamming distance use the full budget.
  have t0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have total := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr low).trans high)
    (pow_nonneg t0.le 8)
  rw [show (t : ℝ) * (2 * (Nat.card (I × Fin b) / (2 * (t : ℝ) ^ 9))) * t ^ 8 =
    Nat.card (I × Fin b) by field_simp] at total
  exact_mod_cast total

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
