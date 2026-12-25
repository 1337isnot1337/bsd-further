/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
import Mathlib.Tactic.LinearCombination

/-! # Abstract Wick expansion, block exchange and CAR

Part of the shifted crossing proof.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/WickFields

/-! # Normal-ordered fields and single contractions

The creator and annihilator parts of each field take values in an associative
algebra. Moving a creator or annihilator through a normal product gives one
contraction for each removed field, with a sign determined by its position.
-/

namespace Fermion

open scoped BigOperators

variable {α k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/--
Normal ordering puts the creator part of the first field on the left and
its annihilator part on the right, crossing every remaining field.
-/
def normal (k : Type*) [CommRing k] [Algebra k E] (C A : α → E) : List α → E
  | [] => 1
  | f :: r => C f * normal k C A r + (-1 : k) ^ r.length • (normal k C A r * A f)

/--
Contract a scalar `φ` against each position of `l` in turn. The summand at
position `i` has sign `(-1) ^ i` and evaluates `F` on the word with that field erased.
-/
private def contractAt (φ : α → k) (l : List α) (F : List α → E) : E :=
  ∑ i : Fin l.length, ((-1 : k)^i.val * φ l[i.val]) • F (l.eraseIdx i.val)

private lemma contractAt_cons (φ : α → k) (x : α) (l : List α) (F : List α → E) :
    contractAt φ (x :: l) F =
      φ x • F l - contractAt φ l (fun u => F (x :: u)) := by
  unfold contractAt
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp [pow_succ, sub_eq_add_neg, Finset.sum_neg_distrib]

private lemma sign_erase (l : List α) (i : Fin l.length) :
    (-1 : k)^(l.eraseIdx i.val).length = -((-1 : k)^l.length) := by
  conv_rhs => rw [← List.length_eraseIdx_add_one i.isLt, pow_succ]
  simp

/-- Contracting against a word whose head is a normal-ordered field. -/
private theorem contractAt_normal_cons (C A : α → E) (φ : α → k) (f : α) (r : List α)
    : contractAt φ (f :: r) (normal k C A)
      = φ f • normal k C A r - C f * contractAt φ r (normal k C A)
        + (-1 : k) ^ r.length • (contractAt φ r (normal k C A) * A f) := by
  rw [contractAt_cons]
  simp only [contractAt, normal, sign_erase, smul_add, neg_smul, smul_neg, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_smul_comm,
    smul_mul_assoc, smul_comm ((-1 : k) ^ r.length)]
  abel

/--
An operator with scalar anticommutators against both parts of each field
contracts against their sum. This gives both directions of the Wick expansion.
-/
private theorem field_mul_normal (C A : α → E) (D : E) (φ ψ : α → k)
    (hc : ∀ y, D * C y + C y * D = algebraMap k E (φ y))
    (ha : ∀ y, D * A y + A y * D = algebraMap k E (ψ y)) (r : List α)
    : D * normal k C A r = (-1 : k) ^ r.length • (normal k C A r * D)
        + contractAt (fun y ↦ φ y + ψ y) r (normal k C A) := by
  induction r with
  | nil => simp [normal, contractAt]
  | cons f r ih =>
    have sign : (-1 : k) ^ r.length * (-1 : k) ^ r.length = 1 := by
      rw [← mul_pow]
      simp
    rw [contractAt_normal_cons, normal, List.length_cons, pow_succ, mul_neg_one, neg_smul]
    -- Cross the creator before the tail and the annihilator after the tail.
    rw [mul_add, mul_smul_comm, ← mul_assoc D, ← mul_assoc D,
      eq_sub_of_add_eq (hc f), sub_mul, mul_assoc (C f)]
    simp only [ih, mul_add, mul_smul_comm, smul_mul_assoc, add_mul, smul_add, smul_smul,
      sign, one_smul, mul_assoc, eq_sub_of_add_eq (ha f), mul_sub,
      Algebra.algebraMap_eq_smul_one, one_mul, mul_one, add_smul]
    abel

/--
The one-annihilator Wick identity. The summand with index `j` contracts
the annihilator against the field at position `j`.
-/
theorem ann_mul_normal
    (C A : α → E) (κ : α → α → k) (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (haa : ∀ x y, A x * A y + A y * A x = 0) (x : α) (r : List α)
    : A x * normal k C A r
      = (-1 : k) ^ r.length • (normal k C A r * A x)
        + ∑ j : Fin r.length,
            ((-1 : k) ^ j.val * κ x r[j.val]) • normal k C A (r.eraseIdx j.val) := by
  simpa only [add_zero, contractAt] using
    field_mul_normal C A (A x) (κ x) (fun _ ↦ 0) (hac x) (by simpa using haa x) r

/-- Moving a creator from the right to the left negates the transposed contraction. -/
private theorem normal_mul_creator
    (C A : α → E) (κ : α → α → k) (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (hcc : ∀ x y, C x * C y + C y * C x = 0) (x : α) (r : List α)
    : (-1 : k) ^ r.length • (normal k C A r * C x) = C x * normal k C A r
        + contractAt (fun y ↦ -κ y x) r (normal k C A) := by
  have h := field_mul_normal C A (C x) (fun _ ↦ 0) (fun y ↦ κ y x)
    (by simpa using hcc x) (fun y ↦ (add_comm _ _).trans (hac y x)) r
  rw [h]
  simp [contractAt, Finset.sum_neg_distrib]

end Fermion

end

section -- Fermion/WickOrder

/-! # Partial matchings in the product of two normal-ordered fermion words

A matching either retains the first field of the left word, or pairs it with
one remaining field of the right word and erases that field. The matched
scalar is central, and its sign counts the intervening fields.
-/

namespace Fermion

open scoped BigOperators

variable {α : Type*}

/-- Partial bipartite matchings of the positions of two words. -/
def Matching : List α → List α → Type
  | [], _ => Unit
  | _ :: l, r => Matching l r ⊕ Σ j : Fin r.length, Matching l (r.eraseIdx j.val)

instance matchingFintype : (l r : List α) → Fintype (Matching l r)
  | [], _ => inferInstanceAs (Fintype Unit)
  | _ :: l, r => by
    letI := matchingFintype l r
    letI (j : Fin r.length) := matchingFintype l (r.eraseIdx j.val)
    exact inferInstanceAs (Fintype (_ ⊕ Σ _ : Fin r.length, _))

namespace Matching

/-- All unmatched fields, in their original order across both blocks. -/
def residual : {l r : List α} → Matching l r → List α
  | [], r, _ => r
  | x :: _, _, .inl m => x :: residual m
  | _ :: _, _, .inr ⟨_, m⟩ => residual m

/--
The product of all scalar kernels, with the sign from bringing each matched
pair together in the order first-field then second-field.
-/
def weight {k : Type*} [CommRing k] (κ : α → α → k) : {l r : List α} → Matching l r → k
  | [], _, _ => 1
  | _ :: _, _, .inl m => weight κ m
  | x :: l, r, .inr ⟨j, m⟩ => ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) * weight κ m

/-- Erasing the two fields of a pair preserves the parity of the total length. -/
theorem residual_sign {k : Type*} [CommRing k] (l r : List α) (p : Matching l r)
    : (-1 : k) ^ (residual p).length = (-1 : k) ^ l.length * (-1 : k) ^ r.length := by
  induction l generalizing r with
  | nil => simp [residual]
  | cons x l ih =>
    rcases p with p | ⟨j, p⟩
    · simpa [residual, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun v : k ↦ v * (-1)) (ih r p)
    · rw [residual, ih, sign_erase, List.length_cons, pow_succ]
      simp

end Matching

variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E]

/-- Evaluate each signed matching on an arbitrary function of its residual word. -/
def wickSum (κ : α → α → k) (H : List α → E) (l r : List α) : E :=
  ∑ p : Matching l r, p.weight κ • H p.residual

/-- The head either stays in the residual word or contracts with one position of `r`. -/
theorem wickSum_cons (κ : α → α → k) (H : List α → E) (x : α) (l r : List α)
    : wickSum κ H (x :: l) r
      = wickSum κ (fun w ↦ H (x :: w)) l r
        + ∑ j : Fin r.length, ((-1 : k) ^ l.length * ((-1 : k) ^ j.val * κ x r[j.val])) •
            wickSum κ H l (r.eraseIdx j.val) := by
  unfold wickSum
  change (∑ p : Matching l r ⊕ (Σ j : Fin r.length, Matching l (r.eraseIdx j.val)), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Matching.residual, Matching.weight, Finset.smul_sum, smul_smul]

variable (C A : α → E) (κ : α → α → k)

private theorem wickSum_normal_cons (x : α) (l r : List α)
    : wickSum κ (fun w ↦ normal k C A (x :: w)) l r
      = C x * wickSum κ (normal k C A) l r
        + ((-1 : k) ^ l.length * (-1 : k) ^ r.length) • (wickSum κ (normal k C A) l r * A x) := by
  simp only [wickSum, normal, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [Matching.residual_sign, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul,
    mul_comm (m.weight κ) _]

/--
The finite Wick expansion for two normal products. Each partial matching
contracts only pairs between the two blocks, and the remaining fields stay
inside a single normal product in their original order.
-/
theorem normal_mul_normal
    (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (haa : ∀ x y, A x * A y + A y * A x = 0) (l r : List α)
    : normal k C A l * normal k C A r
      = ∑ p : Matching l r, p.weight κ • normal k C A p.residual := by
  change _ = wickSum κ (normal k C A) l r
  induction l generalizing r with
  | nil =>
    change (1 : E) * normal k C A r = ∑ _ : Unit, (1 : k) • normal k C A r
    simp
  | cons x l ih =>
    rw [normal, wickSum_cons, wickSum_normal_cons, ← ih]
    simp_rw [← ih]
    rw [add_mul, smul_mul_assoc, mul_assoc, mul_assoc, ann_mul_normal C A κ hac haa, mul_add,
      smul_add, Finset.mul_sum, Finset.smul_sum, mul_smul_comm, smul_smul, mul_assoc, add_assoc]
    simp only [mul_smul_comm, smul_smul]

/--
Expand the signed reversed product on the same matchings as the forward
product. In the step for `x :: l`, move the creator of `x` left through `r`.
Its annihilator is already on the right. Erasing a partner from `r` changes
the sign for exchanging the remaining blocks by a factor of `(-1) ^ l.length`.
-/
theorem normal_mul_normal_reverse
    (hac : ∀ x y, A x * C y + C y * A x = algebraMap k E (κ x y))
    (hcc : ∀ x y, C x * C y + C y * C x = 0) (l r : List α)
    : (-1 : k) ^ (l.length * r.length) • (normal k C A r * normal k C A l)
      = wickSum (fun x y ↦ -κ y x) (normal k C A) l r := by
  induction l generalizing r with
  | nil =>
    change (-1 : k) ^ (0 * r.length) • (normal k C A r * 1)
      = ∑ _ : Unit, (1 : k) • normal k C A r
    simp
  | cons x l ih =>
    rw [normal, wickSum_cons, wickSum_normal_cons, ← ih]
    simp_rw [← ih]
    rw [List.length_cons, Nat.succ_mul, pow_add, mul_add, mul_smul_comm, ← mul_assoc,
      smul_add, ← smul_smul, ← smul_mul_assoc, normal_mul_creator C A κ hac hcc,
      add_mul, smul_add, add_right_comm]
    congr 1
    · congr 1
      · rw [mul_assoc, mul_smul_comm]
      · simp only [smul_mul_assoc, smul_smul, mul_assoc, mul_comm]
    rw [contractAt, Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have sign : (-1 : k) ^ l.length * (-1 : k) ^ (l.length * (r.eraseIdx j.val).length)
        = (-1 : k) ^ (l.length * r.length) := by
      rw [← pow_add, add_comm l.length, ← Nat.mul_succ, Nat.succ_eq_add_one,
        List.length_eraseIdx_add_one j.isLt]
    rw [smul_mul_assoc, smul_comm, smul_smul, smul_smul,
      mul_comm ((-1 : k) ^ l.length), mul_assoc _ ((-1 : k) ^ l.length), sign]

end Fermion

end

section -- Fermion/CARWeighted

/-! # Fermionic anticommutation for finite superpositions of modes

A finite linear combination of creation or deletion modes preserves the
anticommutation rules by bilinearity. The mixed contraction is the scalar
dot product of the two coefficient families.
-/

namespace Fermion

open Finset

variable {k E ι : Type*} [CommRing k] [Ring E] [Algebra k E] [Fintype ι]

/-- Bilinearity of the anticommutator over a finite set of modes. -/
private theorem weighted_anticommutator (a c : ι → E) (v w : ι → k)
    : (∑ i, v i • a i) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ i, v i • a i)
      = ∑ i, ∑ j, (v i * w j) • (a i * c j + c j * a i) := by
  simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, smul_add]
  rw [Finset.sum_comm (f := fun j i ↦ (w j * v i) • (a i * c j)), ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by simp [Finset.sum_add_distrib, mul_comm]

/-- Two linear combinations of mutually anticommuting modes anticommute. -/
theorem weighted_same_modes (a : ι → E) (h : ∀ i j, a i * a j + a j * a i = 0) (v w : ι → k)
    : (∑ i, v i • a i) * (∑ j, w j • a j) + (∑ j, w j • a j) * (∑ i, v i • a i) = 0 := by
  rw [weighted_anticommutator]
  simp [h]

/-- The mixed creation–deletion contraction is the scalar pairing of the coefficients. -/
theorem weighted_mixed_modes
    [DecidableEq ι]
    (a c : ι → E) (h : ∀ i j, a i * c j + c j * a i = if i = j then 1 else 0)
    (v w : ι → k)
    : (∑ i, v i • a i) * (∑ j, w j • c j) + (∑ j, w j • c j) * (∑ i, v i • a i)
      = algebraMap k E (∑ i, v i * w i) := by
  rw [weighted_anticommutator]
  simp [h, smul_ite, Algebra.algebraMap_eq_smul_one]

end Fermion

end

section -- Fermion/CARSign

/-! # Signs of the ordered fermion basis

Changing the occupation of mode `j` reverses the wedge sign at `i` exactly
when `j < i`.
-/

namespace Fermion

open Finset

theorem wedgeSign_insert (i : ℕ) {s : State} {j : ℕ} (hj : j ∉ s)
    : wedgeSign i (insert j s) = (if j < i then -1 else 1) * wedgeSign i s := by
  by_cases hji : j < i
  · simp [wedgeSign, filter_insert, hji, Finset.notMem_mono (filter_subset _ _) hj, pow_succ]
  · simp [wedgeSign, filter_insert, hji]

theorem wedgeSign_erase (i : ℕ) {s : State} {j : ℕ} (hj : j ∈ s)
    : wedgeSign i (s.erase j) = (if j < i then -1 else 1) * wedgeSign i s := by
  have h := wedgeSign_insert i (s := s.erase j) (j := j) (notMem_erase _ _)
  rw [insert_erase hj] at h
  rw [h]
  split <;> simp

theorem wedgeSign_mul_self (i : ℕ) (s : State) : wedgeSign i s * wedgeSign i s = 1 := by
  simp [wedgeSign, ← mul_pow]

end Fermion

end

section -- Fermion/Fock

/-! # Finite fermion creation and annihilation matrices

The basis vectors are ordered subsets of the modes below a finite cutoff.
Inserting or erasing a mode has the sign of sorting it past the smaller occupied modes.
-/

namespace Fermion

open Finset
open scoped BigOperators

abbrev FockState (N : ℕ) := ↥((range N).powerset)

def FockState.erase {N : ℕ} (S : FockState N) (r : ℕ) : FockState N :=
  ⟨S.val.erase r, mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp S.property))⟩

def FockState.insert {N : ℕ} (S : FockState N) (r : Fin N) : FockState N := ⟨
  Insert.insert r.val S.val,
  mem_powerset.mpr <| insert_subset (mem_range.mpr r.isLt) (mem_powerset.mp S.property)
⟩

variable (K : Type*) [CommRing K] {N : ℕ}

/-- Exterior multiplication by the basis vector at mode `r`. -/
def creation (r : Fin N) : Matrix (FockState N) (FockState N) K :=
  Matrix.of fun α β ↦
    if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0

/-- Contraction against the basis vector at mode `r`. -/
def annihilation (r : Fin N) : Matrix (FockState N) (FockState N) K := (creation K r).transpose

theorem creation_apply (r : Fin N) (α β : FockState N)
    : creation K r α β
      = if r.val ∈ α.val then if α.erase r = β then (wedgeSign r α.val : K) else 0 else 0 :=
  rfl

theorem annihilation_apply (r : Fin N) (α β : FockState N)
    : annihilation K r α β
      = if r.val ∈ α.val then
          0
        else if α.insert r = β then
          (wedgeSign r α.val : K)
        else
          0 := by
  change creation K r β α = _
  rw [creation_apply]
  by_cases hβ : r.val ∈ β.val
  · by_cases h : β.erase r = α
    · subst α
      have he : (β.erase r).insert r = β := Subtype.ext (insert_erase hβ)
      simp [hβ, he, show (β.erase r).val = β.val.erase r.val from rfl, wedgeSign_erase _ hβ]
    · by_cases ha : r.val ∈ α.val
      · simp [hβ, h, ha]
      · have hi : α.insert r ≠ β := by
          intro he
          apply h
          apply Subtype.ext
          have he' := congrArg Subtype.val he
          change insert r.val α.val = β.val at he'
          change β.val.erase r.val = α.val
          rw [← he', erase_insert ha]
        simp [hβ, h, ha, hi]
  · have hi : α.insert r ≠ β := by
      intro he
      apply hβ
      rw [← he]
      exact mem_insert_self _ _
    simp [hβ, hi]

theorem creation_mul_apply
    (r : Fin N) (B : Matrix (FockState N) (FockState N) K) (α β : FockState N)
    : (creation K r * B) α β
      = if r.val ∈ α.val then (wedgeSign r α.val : K) * B (α.erase r) β else 0 := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, creation_apply, h, ite_mul]

theorem mul_annihilation_apply
    (r : Fin N) (B : Matrix (FockState N) (FockState N) K) (α β : FockState N)
    : (B * annihilation K r) α β
      = if r.val ∈ β.val then B α (β.erase r) * (wedgeSign r β.val : K) else 0 := by
  classical
  by_cases h : r.val ∈ β.val <;> simp [Matrix.mul_apply, annihilation, creation_apply, h, mul_ite]

theorem annihilation_mul_apply
    (r : Fin N) (B : Matrix (FockState N) (FockState N) K) (α β : FockState N)
    : (annihilation K r * B) α β
      = if r.val ∈ α.val then 0 else (wedgeSign r α.val : K) * B (α.insert r) β := by
  classical
  by_cases h : r.val ∈ α.val <;> simp [Matrix.mul_apply, annihilation_apply, h, ite_mul]

/-- Two creations anticommute, including the repeated-mode case. -/
theorem creation_mul_creation (i j : Fin N)
    : creation K i * creation K j + creation K j * creation K i = 0 := by
  ext α β
  change (creation K i * creation K j) α β + (creation K j * creation K i) α β = 0
  simp only [creation_mul_apply, creation_apply]
  have herase (r s : ℕ) : (α.erase r).erase s = (α.erase s).erase r := Subtype.ext erase_right_comm
  have hval (r : ℕ) : (α.erase r).val = α.val.erase r := rfl
  by_cases hij : i.val = j.val
  · have h : i = j := Fin.ext hij
    subst j
    simp [hval]
  · have hji := Ne.symm hij
    by_cases hi : i.val ∈ α.val <;> by_cases hj : j.val ∈ α.val
      <;> simp [hi, hj, hval, hij, hji, herase i j]
    split
    · rw [wedgeSign_erase _ hi, wedgeSign_erase _ hj]
      rcases lt_or_gt_of_ne hij with h | h <;> simp [h, not_lt.mpr h.le] <;> ring
    · simp

/-- Two annihilations anticommute. -/
theorem annihilation_mul_annihilation (i j : Fin N)
    : annihilation K i * annihilation K j + annihilation K j * annihilation K i = 0 := by
  simpa only [annihilation, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero] using
    congrArg Matrix.transpose (creation_mul_creation K j i)

/--
Creating a mode and contracting a mode have anticommutator equal to the
identity for coincident modes and zero for distinct modes.
-/
theorem annihilation_mul_creation (r s : Fin N)
    : annihilation K r * creation K s + creation K s * annihilation K r
      = if r = s then 1 else 0 := by
  classical
  ext α β
  rw [Matrix.add_apply, annihilation_mul_apply, creation_mul_apply]
  by_cases hrs : r = s
  · subst s
    rw [ite_eq_left (rfl : r = r), Matrix.one_apply]
    have hsq : (wedgeSign r α.val : K) * (wedgeSign r α.val : K) = 1 := by
      rw [← Int.cast_mul, wedgeSign_mul_self, Int.cast_one]
    by_cases h : r.val ∈ α.val
    · have he : (α.erase r).insert r = α := Subtype.ext (insert_erase h)
      simp [h, annihilation_apply, show (α.erase r).val = α.val.erase r.val from rfl, he,
        wedgeSign_erase _ h, mul_ite, hsq]
    · have he : (α.insert r).erase r = α := Subtype.ext (erase_insert h)
      simp [h, creation_apply, show (α.insert r).val = insert r.val α.val from rfl, he,
        wedgeSign_insert _ h, mul_ite, hsq]
  · have hn : r.val ≠ s.val := fun h ↦ hrs (Fin.ext h)
    have hins : (α.insert r).val = insert r.val α.val := rfl
    have hera : (α.erase s).val = α.val.erase s.val := rfl
    have hcomm : (α.insert r).erase s = (α.erase s).insert r := Subtype.ext (erase_insert_of_ne hn)
    rw [ite_eq_right hrs, Matrix.zero_apply]
    by_cases hr : r.val ∈ α.val <;> by_cases hs : s.val ∈ α.val
      <;> simp [hr, hs, creation_apply, annihilation_apply, hins, hera, hn, hn.symm, hcomm]
    by_cases hb : (α.erase s).insert r = β
    · rw [ite_eq_left hb, ite_eq_left hb, wedgeSign_insert _ hr, wedgeSign_erase _ hs]
      rcases lt_or_gt_of_ne hn with h | h
      · simp [h, not_lt_of_gt h, mul_comm]
      · simp [h, not_lt_of_gt h, mul_comm]
    · simp [hb]

end Fermion

end

section -- Fermion/WickContraction

/-! # Scalar contractions between finite fermionic fields -/

namespace Fermion

/--
The scalar obtained when the annihilation part of one field crosses the
creation part of the other, with the modes truncated at `N`.
-/
noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel) : LaurentPolynomial ℤ :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val

end Fermion

end

section -- Fermion/WickFinite

/-! # Finite exterior-algebra matrices for the Laurent fields -/

noncomputable section
namespace Fermion

/-- Creation part of a differentiated field with modes below `N`. -/
def creationField (N : ℕ) (f : FieldLabel)
    : Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, creationCoeff f r.val • creation (LaurentPolynomial ℤ) r

/-- Annihilation part of a differentiated field with modes below `N`. -/
def annihilationField (N : ℕ) (f : FieldLabel)
    : Matrix (FockState N) (FockState N) (LaurentPolynomial ℤ) :=
  ∑ r : Fin N, annihilationCoeff f r.val • annihilation (LaurentPolynomial ℤ) r

end Fermion

end

end

section -- Fermion/WickFiniteExpansion

/-! # Wick expansion of the truncated differentiated fields -/

noncomputable section
namespace Fermion

open scoped BigOperators

theorem creationField_anticommute (N : ℕ) (f g : FieldLabel)
    : creationField N f * creationField N g + creationField N g * creationField N f = 0 :=
  weighted_same_modes _ (creation_mul_creation (LaurentPolynomial ℤ)) _ _

theorem annihilationField_anticommute (N : ℕ) (f g : FieldLabel)
    : annihilationField N f * annihilationField N g + annihilationField N g * annihilationField N f
      = 0 :=
  weighted_same_modes _ (annihilation_mul_annihilation (LaurentPolynomial ℤ)) _ _

theorem annihilationField_creationField (N : ℕ) (f g : FieldLabel)
    : annihilationField N f * creationField N g + creationField N g * annihilationField N f
      = algebraMap (LaurentPolynomial ℤ) _ (contractionPolynomial N f g) :=
  weighted_mixed_modes _ _ (annihilation_mul_creation (LaurentPolynomial ℤ)) _ _

/-- Wick expansion for the actual exterior-algebra operators at finite cutoff. -/
theorem finite_normal_mul_normal (N : ℕ) (l r : List FieldLabel)
    : normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) l
        * normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) r
      = ∑ p : Matching l r, p.weight (contractionPolynomial N) •
          normal (LaurentPolynomial ℤ) (creationField N) (annihilationField N) p.residual :=
  normal_mul_normal _ _ _ (annihilationField_creationField N) (annihilationField_anticommute N) l r

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
