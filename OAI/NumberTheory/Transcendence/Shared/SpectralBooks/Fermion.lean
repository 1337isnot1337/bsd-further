/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! # State labels, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/Fermion

/-! # The energy grading of integral fermionic states -/

namespace Fermion

open Finset

abbrev State := Finset ℕ

/-- Twice the fermionic energy; each occupied mode `i` costs `2*i+1`. -/
def weight (S : State) : ℕ := ∑ i ∈ S, (2*i + 1)

theorem mode_lt_weight {S : State} {i : ℕ} (hi : i ∈ S) : i < weight S := by
  have h := Finset.single_le_sum (f := fun j : ℕ ↦ 2 * j + 1) (fun _ _ ↦ Nat.zero_le _) hi
  unfold weight
  omega

theorem card_le_weight (S : State) : S.card ≤ weight S := by
  simpa only [weight, sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := S) (f := fun _ : ℕ ↦ 1) (g := fun j ↦ 2 * j + 1) (fun i _ ↦ by omega)

/--
The finite list of all states below an integer bound on doubled energy.
A negative bound gives the empty list.
-/
def states (B : ℤ) : Finset State := ((range B.toNat).powerset).filter (fun S ↦ (weight S : ℤ) ≤ B)

@[simp]
theorem mem_states {S : State} {B : ℤ} : S ∈ states B ↔ (weight S : ℤ) ≤ B := by
  simp only [states, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  apply mem_range.mpr
  exact (mode_lt_weight hi).trans_le (by omega)

@[simp]
theorem empty_mem_states_nat (H : ℕ) : ∅ ∈ states (H : ℤ) := by simp [weight]


/-- Restrict to one cardinality slice to use square determinants. This costs
only a polynomial factor in dimension. -/
theorem wide (H : ℕ) :
    ∃ k, (states H).card ≤ (H+1) * ((states H).filter (·.card = k)).card := by
  obtain ⟨k, _, hk⟩ := exists_max_image (range (H+1))
    (fun k => ((states H).filter (·.card = k)).card) (by simp)
  have hc : Set.MapsTo Finset.card (↑(states H) : Set State) (↑(range (H+1)) : Set ℕ) := by
    intro S h
    exact mem_range.mpr (Nat.lt_succ_iff.mpr ((card_le_weight S).trans
      (Int.ofNat_le.mp (mem_states.mp h))))
  refine ⟨k, ?_⟩
  rw [card_eq_sum_card_fiberwise hc]
  simpa using sum_le_sum hk

noncomputable def arity (H : ℕ) := (wide H).choose

abbrev Label (H : ℕ) := ↥((states H).filter (·.card = arity H))

theorem card_label (H : ℕ) : (states H).card ≤ (H+1)*Fintype.card (Label H) := by
  rw [Fintype.card_coe]
  exact (wide H).choose_spec

theorem label_arity {H : ℕ} (i : Label H) : i.val.card = arity H := (mem_filter.mp i.property).2

theorem label_weight_le {H : ℕ} (i : Label H) : weight i.val ≤ H :=
  Int.ofNat_le.mp (mem_states.mp (mem_filter.mp i.property).1)

end Fermion

end

section -- Fermion/FermionFactor

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

/-- A pair of integral factorizations on the two transverse flattenings. -/
structure Factors (I A P M : Type*) where
  plusLeft : I → A → P → ℤ
  plusRight : I → A → P → ℤ
  minusLeft : I → A → M → ℤ
  minusRight : I → A → M → ℤ

def Factors.entry
    {I A P M : Type*} [Fintype P] [Fintype M] (F : Factors I A P M) (i j : I) (α β : A)
    : ℤ :=
  (∑ k, F.plusLeft i α k * F.plusRight j β k) + ∑ k, F.minusLeft i β k * F.minusRight j α k

/--
Multiplying in the first label removes the unimodular pairing without
altering the size of either channel.
-/
def Factors.rowMap {I A P M : Type*} [Fintype I] (F : Factors I A P M) (B : Matrix I I ℤ)
    : Factors I A P M where
  plusLeft i α k := ∑ l, B i l * F.plusLeft l α k
  plusRight := F.plusRight
  minusLeft i β k := ∑ l, B i l * F.minusLeft l β k
  minusRight := F.minusRight

theorem Factors.rowMap_entry
    {I A P M : Type*} [Fintype I] [Fintype P] [Fintype M]
    (F : Factors I A P M) (B : Matrix I I ℤ) (i j : I) (α β : A)
    : (F.rowMap B).entry i j α β = ∑ l, B i l * F.entry l j α β := by
  simp only [Factors.rowMap, Factors.entry, sum_mul, mul_add, mul_sum, mul_assoc, sum_add_distrib]
  congr 1 <;> rw [sum_comm]

end Fermion

end

end

section -- Fermion/Pascal

/-! # Pascal minors in the integral fermion pairing -/

namespace Fermion

open Matrix Finset

/--
Minor on increasing lists of occupied modes, extended by zero when the
lists have different cardinalities.
-/
noncomputable def stateMinor (f : ℕ → ℕ → ℤ) (I J : Finset ℕ) : ℤ :=
  if h : J.card = I.card then
    (Matrix.of fun i j : Fin I.card ↦ f (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j)).det
  else
    0

/-- Exterior minor of the lower-triangular Pascal matrix. -/
noncomputable def pascalMinor := stateMinor (fun i j ↦ (i.choose j : ℤ))

/-- The row sign in the binomial pairing. -/
def pairingSign (I : Finset ℕ) : ℤ := (-1) ^ (∑ i ∈ I, i)

/-- Integral coefficient of the fully contracted fermion fields. -/
noncomputable def pairing (I J : Finset ℕ) : ℤ :=
  pairingSign I * stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J

/--
The scalar product of two truncated Pascal rows is the symmetric
binomial coefficient of their indices.
-/
theorem pascal_gram_entry {N i j : ℕ} (hi : i < N)
    : (∑ k ∈ range N, (i.choose k : ℤ) * (j.choose k : ℤ)) = ((i + j).choose i : ℤ) := by
  have hN
      : (∑ k ∈ range N, i.choose k * j.choose k) = ∑ k ∈ range (i+1), i.choose k * j.choose k := by
    symm
    apply sum_subset_zero_on_sdiff (range_mono hi) <;> simp_all [Nat.choose_eq_zero_of_lt]
  exact_mod_cast hN.trans (by
    rw [Nat.add_comm i j, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (mem_range_succ_iff.mp hk), mul_comm])

end Fermion

end

section -- Fermion/PascalBinet

/-! # Cauchy–Binet factorization of the fermion Gram minors -/

namespace Fermion

open Finset Matrix

-- Reconstitute the principal-minor form of Cauchy–Binet.
open Polynomial in
private theorem principal
    {k : ℕ} {m : Type} [Fintype m] [DecidableEq m] (A : Matrix (Fin k) m ℤ) (B : Matrix m (Fin k) ℤ)
    : Matrix.det (A * B)
      = ∑ s ∈ (Finset.univ : Finset m).powersetCard k,
          Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  have hcomm
      : Matrix.det (1 + (X : ℤ[X]) • (A * B).map C)
        = Matrix.det (1 + (X : ℤ[X]) • (B * A).map C) := by
    simpa only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] using
      Matrix.det_one_add_mul_comm ((X : ℤ[X]) • A.map C) (B.map C)
  rw [← Polynomial.coeff_det_X_add_C_card (A * B) 1, Matrix.map_one C (map_zero C) (map_one C),
    add_comm, hcomm, Matrix.coeff_det_one_add_X_smul_eq_sum_minors, Fintype.card_fin]

theorem stateMinor_of_card
    (f : ℕ → ℕ → ℤ) {I J : Finset ℕ} {k : ℕ} (hI : I.card = k) (hJ : J.card = k)
    : stateMinor f I J
      = (Matrix.of fun i j : Fin k ↦ f (I.orderEmbOfFin hI i) (J.orderEmbOfFin hJ j)).det := by
  subst k
  rw [stateMinor, dite_eq_left hJ]

private theorem sum_powersetCard_fin_val {M : Type*} [AddCommMonoid M] (N k : ℕ) (F : Finset ℕ → M)
    : ∑ S ∈ (univ : Finset (Fin N)).powersetCard k, F (S.map Fin.valEmbedding)
      = ∑ S ∈ (range N).powersetCard k, F S := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, sum_map]
  rfl

/-- Sorted column indices of a subset of `Fin N` agree with the sorted natural indices. -/
private theorem orderEmb_map_val {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) (i : Fin k)
    : (S.orderEmbOfFin hS i : ℕ)
      = (S.map Fin.valEmbedding).orderEmbOfFin ((card_map _).trans hS) i := by
  apply congrFun (orderEmbOfFin_unique _ _
    (Fin.val_strictMono.comp (S.orderEmbOfFin hS).strictMono))
  intro j
  exact mem_map.mpr ⟨_, S.orderEmbOfFin_mem hS j, rfl⟩

/--
The fully contracted binomial minor factors through the exterior Pascal matrix.
The cutoff can be chosen using the largest occupied mode of the left state alone.
-/
theorem pascal_gram_minor {N : ℕ} {I J : Finset ℕ} (hI : I ⊆ range N)
    : stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J
      = ∑ S ∈ (range N).powerset, pascalMinor I S * pascalMinor J S := by
  classical
  by_cases hJ : J.card = I.card
  · let rows (U : Finset ℕ) (h : U.card = I.card) : Matrix (Fin I.card) (Fin N) ℤ :=
      Matrix.of fun i k ↦ ((U.orderEmbOfFin h i).choose k : ℤ)
    let A := rows I rfl
    let B := rows J hJ
    have hgram : stateMinor (fun i j ↦ ((i + j).choose i : ℤ)) I J = (A * B.transpose).det := by
      rw [stateMinor_of_card _ rfl hJ]
      congr 1
      ext i j
      change _ = ∑ k : Fin N, _
      exact ((Fin.sum_univ_eq_sum_range _ _).trans <| pascal_gram_entry (j := J.orderEmbOfFin hJ j)
        (mem_range.mp (hI (I.orderEmbOfFin_mem rfl i)))).symm
    rw [hgram, principal]
    let F := fun S ↦ pascalMinor I S * pascalMinor J S
    calc
      _ = ∑ S ∈ (univ : Finset (Fin N)).powersetCard I.card, F (S.map Fin.valEmbedding) := by
        apply sum_congr rfl
        intro S hS
        have hc := (mem_powersetCard.mp hS).2
        let e := (S.orderIsoOfFin hc).toEquiv
        let col := fun i : Fin I.card ↦ S.orderEmbOfFin hc i
        have minor (U : Finset ℕ) (h : U.card = I.card)
            : ((rows U h).submatrix id col).det = pascalMinor U (S.map Fin.valEmbedding) := by
          rw [pascalMinor, stateMinor_of_card _ h ((card_map _).trans hc)]
          congr 1
          ext i j
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, rows, col, orderEmb_map_val]
        rw [← Matrix.det_submatrix_equiv_self e]
        change ((B.transpose * A).submatrix col col).det = _
        rw [← Matrix.submatrix_mul_equiv B.transpose A col (Equiv.refl _) col, Matrix.det_mul]
        change ((B.submatrix id col).transpose).det * (A.submatrix id col).det = _
        rw [Matrix.det_transpose, minor I rfl, minor J hJ, mul_comm]
      _ = ∑ S ∈ (range N).powersetCard I.card, F S := sum_powersetCard_fin_val ..
      _ = _ := by
        apply sum_subset (by simp [powersetCard_eq_filter])
        intro S hS hout
        have hc : S.card ≠ I.card := fun h ↦ hout (mem_powersetCard.mpr ⟨mem_powerset.mp hS, h⟩)
        simp [F, pascalMinor, stateMinor, hc]
  · rw [stateMinor, dite_eq_right hJ]
    symm
    apply sum_eq_zero
    intro S _
    by_cases hS : S.card = I.card
    · have hSJ : S.card ≠ J.card := fun h ↦ hJ (h.symm.trans hS)
      simp [pascalMinor, stateMinor, hSJ]
    · simp [pascalMinor, stateMinor, hS]

end Fermion

end

section -- Fermion/PascalTriangular

/-! # The energy filtration of the exterior Pascal matrix -/

namespace Fermion

open Finset Matrix

/-- A principal minor is lower triangular with every diagonal entry equal to one. -/
@[simp]
theorem pascalMinor_self (I : Finset ℕ) : pascalMinor I I = 1 := by
  classical
  unfold pascalMinor stateMinor
  rw [dite_eq_left rfl, Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    change i < j at hij
    simp [Nat.choose_eq_zero_of_lt ((I.orderEmbOfFin rfl).strictMono hij)]

theorem weight_enumeration (S : Finset ℕ) {k : ℕ} (h : S.card = k)
    : weight S = ∑ i : Fin k, (2 * S.orderEmbOfFin h i + 1) := by
  calc
    weight S = ∑ j ∈ univ.map (S.orderEmbOfFin h).toEmbedding, (2*j + 1) := by
      rw [S.map_orderEmbOfFin_univ]
      rfl
    _ = _ := sum_map _ _ _

/-- At fixed total energy, a matching that can only lower energy
and lowers it strictly at each changed entry must fix every entry.
We use this first for individual modes and then for whole states. -/
private theorem matching_rigid {ι α : Type*} [Fintype ι] (w : α → ℕ) {x y : ι → α}
    (step : ∀ i, x i = y i ∨ w (y i) < w (x i))
    (total : ∑ i, w (x i) ≤ ∑ i, w (y i)) : x = y := by
  funext i
  refine (step i).resolve_right fun h ↦ total.not_gt ?_
  apply sum_lt_sum _ ⟨i, mem_univ i, h⟩
  intro j _
  rcases step j with e | lt
  · exact (congrArg w e.symm).le
  · exact lt.le

/--
In any nonzero Pascal minor, either the occupation sets coincide or the
column occupation has strictly smaller energy than the row occupation.
-/
theorem eq_or_weight_lt_of_pascalMinor_ne_zero {I J : Finset ℕ} (h : pascalMinor I J ≠ 0)
    : I = J ∨ weight J < weight I := by
  classical
  by_cases hc : J.card = I.card
  · simp only [pascalMinor, stateMinor, dite_eq_left hc, Matrix.det_apply', Matrix.of_apply] at h
    obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
    let x (i : Fin I.card) := I.orderEmbOfFin rfl (σ i)
    let y (i : Fin I.card) := J.orderEmbOfFin hc i
    have step (i) : x i = y i ∨ 2 * y i + 1 < 2 * x i + 1 := by
      have ne : ((x i).choose (y i) : ℤ) ≠ 0 :=
        prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (mem_univ i)
      have : y i ≤ x i := le_of_not_gt fun hlt ↦ ne (by simp [Nat.choose_eq_zero_of_lt hlt])
      omega
    refine or_iff_not_imp_right.mpr fun hn ↦ ?_
    have le := le_of_not_gt hn
    rw [weight_enumeration J hc, weight_enumeration I rfl,
      ← Equiv.sum_comp σ (fun i ↦ 2 * I.orderEmbOfFin rfl i + 1)] at le
    have eq : x = y := matching_rigid (fun n ↦ 2 * n + 1) step le
    symm
    refine eq_of_subset_of_card_le ?_ hc.ge
    intro n hn
    obtain ⟨i, hi⟩ := (J.orderIsoOfFin hc).surjective ⟨n, hn⟩
    have e : x i = n := (congrFun eq i).trans (congrArg Subtype.val hi)
    exact e ▸ (show x i ∈ I from I.orderEmbOfFin_mem rfl (σ i))
  · simp [pascalMinor, stateMinor, hc] at h

end Fermion

end

section -- Fermion/PascalInverse

/-! # Integral unimodularity of the fermion pairing

Vandermonde and Cauchy--Binet identify the unsigned pairing with the Gram
matrix of Pascal minors. Energy truncation removes only zero columns from
each row. A permutation preserves total energy, so the only nonzero term
in the Pascal determinant comes from the identity.
-/

namespace Fermion

open Matrix Finset

private noncomputable def pascalMatrix (H : ℕ) : Matrix (Label H) (Label H) ℤ :=
  Matrix.of fun i j ↦ pascalMinor i.val j.val

private theorem det_pascalMatrix (H : ℕ) : (pascalMatrix H).det = 1 := by
  classical
  rw [Matrix.det_apply', sum_eq_single_of_mem 1 (mem_univ _)]
  · simp [pascalMatrix]
  intro σ _ hσ
  by_contra hn
  have step (i : Label H) : (σ i).val = i.val ∨ weight i.val < weight (σ i).val :=
    eq_or_weight_lt_of_pascalMinor_ne_zero
      (prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) i (mem_univ i))
  have eq := matching_rigid weight step (Equiv.sum_comp σ (fun i ↦ weight i.val)).le
  exact hσ (Equiv.ext fun i ↦ Subtype.ext (congrFun eq i))

private theorem gram_pairing (H : ℕ)
    : (Matrix.of (fun i j : Label H ↦ pairing i.val j.val))
      = (Matrix.diagonal (fun i : Label H ↦ pairingSign i.val))
        * (pascalMatrix H * (pascalMatrix H).transpose) := by
  classical
  ext i j
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, pairing, Matrix.mul_apply, Matrix.transpose_apply, pascalMatrix]
  congr 1
  have hset {S : Finset ℕ} (hS : S ∈ (states H).filter (·.card = arity H)) : S ⊆ range H := by
    intro k hk
    exact mem_range.mpr ((mode_lt_weight hk).trans_le (label_weight_le ⟨S, hS⟩))
  rw [pascal_gram_minor (hset i.property)]
  change _ = ∑ a : Label H, pascalMinor i.val a.val * pascalMinor j.val a.val
  rw [Finset.sum_coe_sort ((states H).filter (·.card = arity H))
    (fun S ↦ pascalMinor i.val S * pascalMinor j.val S)]
  symm
  apply sum_subset (fun S hS ↦ mem_powerset.mpr (hset hS))
  intro S _ hS
  by_cases hn : pascalMinor i.val S = 0
  · simp [hn]
  · apply False.elim (hS _)
    apply mem_filter.mpr
    refine ⟨?_, ?_⟩
    · rw [mem_states, Int.ofNat_le]
      rcases eq_or_weight_lt_of_pascalMinor_ne_zero hn with he | he
      · exact he ▸ label_weight_le i
      · exact he.le.trans (label_weight_le i)
    · by_contra hc
      exact hn (by rw [pascalMinor, stateMinor, dite_eq_right (by rwa [label_arity])])

/--
The finite truncated coefficient pairing admits an integral left inverse
for all energy cutoffs, including an empty label set.
-/
theorem pairing_left_inverse (H : ℕ)
    : ∃ A : Matrix (Label H) (Label H) ℤ,
      A * (Matrix.of (fun i j : Label H ↦ pairing i.val j.val)) = 1 := by
  classical
  apply IsUnit.exists_left_inv
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [gram_pairing, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_pascalMatrix, mul_one,
    mul_one, Matrix.det_diagonal]
  apply IsUnit.prod_univ_iff.mpr
  exact fun i ↦ IsUnit.pow _ (isUnit_one.neg)

end Fermion

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
