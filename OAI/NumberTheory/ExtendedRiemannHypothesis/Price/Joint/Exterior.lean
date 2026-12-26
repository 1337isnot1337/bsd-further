/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exterior apparatus

Matrices of creation and contraction, with their signed commutation
identity. We also choose an exterior degree by optimizing log dimension
minus a linear functional.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

section Signs
variable (K : Type*) [CommRing K] {Q : ℕ}

/-- Sign for inserting or removing an index in the ordered exterior monomial. -/
def sign (i : Fin Q) (S : Finset (Fin Q)) : K := (-1) ^ (S.filter (· < i)).card

@[simp]
theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) : sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp]
theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) : sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp]
theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) : sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S)
    : sign K j (insert i S) = if i < j then - sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]

/--
The two orders of creation at one index and contraction at another
give opposite coefficients, including in characteristic two.
-/
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∈ S)
    : sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
    <;> simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢ <;> rw [he] <;> ring
end Signs

open scoped BigOperators

/-- Ordered exterior basis of degree `b` on `Q` generators. -/
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}

/-- Matrix of left exterior multiplication by the `i`th coordinate vector. -/
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K := fun U S =>
  if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0

/-- Matrix of contraction with the `j`th dual coordinate vector. -/
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K := fun R S =>
  if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

/-- A column indexed by subsets has at most one nonzero entry. -/
private theorem sum_column (s : Finset (Fin Q)) (p : Prop) [Decidable p] (h : p → s.card = b)
    (f : Level Q b → K) (v : K) :
    (∑ U, f U * (if p ∧ U.val = s then v else 0)) =
      if hp : p then v * f ⟨s, h hp⟩ else 0 := by
  by_cases hp : p
  · let V : Level Q b := ⟨s, h hp⟩
    have eq (U : Level Q b) : U.val = s ↔ U = V :=
      ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
    simp [hp, eq, mul_ite]
    exact mul_comm _ _
  · simp [hp]

private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b)
    : (contract (b := b) K j * create (b := b) K i) R S
      = if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
          sign K i S.val * sign K j (insert i S.val)
        else
          0 := by
  simp only [Matrix.mul_apply, create, contract]
  rw [sum_column K (b := b + 1) (insert i S.val) (i ∉ S.val) (fun hi => by simp [hi, S.property])]
  by_cases hi : i ∈ S.val <;> simp [hi, mul_ite]

private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1))
    : (create (b := b) K i * contract (b := b) K j) R S
      = if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
          sign K j S.val * sign K i (S.val.erase j)
        else
          0 := by
  simp only [Matrix.mul_apply, create, contract]
  rw [sum_column K (b := b) (S.val.erase j) (j ∈ S.val)
    (fun hj => by rw [Finset.card_erase_of_mem hj, S.property]; rfl)]
  by_cases hj : j ∈ S.val <;> simp [hj, mul_ite]

/--
The creation/contraction anticommutator on degree `b + 1`. Its two
summands factor through degrees `b + 2` and `b` respectively.
-/
theorem anticommutator (i j : Fin Q)
    : contract K j * create K i + create K i * contract K j
      = (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val <;> simp [hi, Matrix.one_apply, Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]

lemma nonempty_Level (h : b ≤ Q) : Nonempty (Level Q b) :=
  Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos h)

open Real in
/-- Choose exterior degree `b + 1` so the two adjacent log dimensions have the
given supporting slope. This is the exact one-sided form of the asymptotic
`r:exteriorlevel` (both upper bounds needed, neither lower bound needed).
Compare `relocation_level_bounds` in
`OAI/LinearAlgebra/SpectralBooks/Levels.lean`, also with exact upper bounds;
since here we only need these one-sided bounds with an interior shift, we
give a shorter proof via finite maximization rather than explicit floors. -/
lemma exists_level (Q : ℕ) (hq : 0 < Q) {d c : ℝ}
    (h : |c| < d * log Q) :
    ∃ b, b + 2 ≤ Q ∧
      d * (log (Nat.card (Level Q (b + 2))) - log (Nat.card (Level Q (b + 1)))) ≤ c ∧
      d * (log (Nat.card (Level Q b)) - log (Nat.card (Level Q (b + 1)))) ≤ -c := by
  obtain ⟨k, hk, hm⟩ := Finset.exists_max_image (Finset.range (Q + 1))
    (fun k => d * log (Q.choose k) - c * k) (by simp)
  rw [Finset.mem_range] at hk
  have h₁ : k ≠ 0 := by
    rintro rfl
    have := hm 1 (by simp [hq])
    simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero,
      mul_one, log_one, mul_zero, sub_zero] at this
    exact ((abs_lt.mp h).2).not_ge (sub_nonpos.mp this)
  have h₂ : k ≠ Q := by
    intro hkQ
    subst k
    have := hm (Q - 1) (by rw [Finset.mem_range]; omega)
    rw [Nat.choose_symm (by omega : 1 ≤ Q), Nat.choose_one_right, Nat.choose_self,
      Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one, log_one] at this
    linarith only [this, (abs_lt.mp h).1]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁
  have u := hm (b+2) (by rw [Finset.mem_range]; omega)
  have l := hm b (by rw [Finset.mem_range]; omega)
  push_cast at u l
  refine ⟨b, by omega, ?_, ?_⟩ <;>
    simp only [Nat.card_eq_fintype_card, card_level] <;> linarith only [u, l]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
