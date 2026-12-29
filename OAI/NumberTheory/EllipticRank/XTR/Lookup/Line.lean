/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Sequence
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv
open scoped Classical

/-! Dirty address shifts by polynomial retrieval along a line. -/
namespace Line
open Polynomial

variable {A K : Type} [Field K] {m : ℕ}
abbrev V (K : Type) (m : ℕ) := Fin m → K

def bits (K : Type) [Field K] (a : Fin m → Bool) : V K m := fun i => if a i then 1 else 0

/-- Interpolate a product of `m` affine factors at `m + 1` distinct points.
Its coefficient of degree `m` is the product of the slopes. -/
lemma recover_prod (t : Fin (m + 1) ↪ K) (slope offset : V K m) :
    (∑ i, (∏ j, (slope j * t i + offset j)) * Lagrange.nodalWeight Finset.univ t i) =
      ∏ j, slope j := by
  let v j : K[X] := C (slope j) * X + C (offset j)
  have linear j : (v j).natDegree ≤ 1 := by
    unfold v
    compute_degree!
  let p := ∏ j, v j
  have bound : p.natDegree ≤ m := by
    refine (natDegree_prod_le ..).trans ?_
    exact (Finset.sum_le_sum (fun j _ => linear j)).trans (by simp)
  have deg : p.degree < ((Finset.univ (α := Fin (m + 1))).card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simpa using bound))
  have top : p.coeff m = ∏ j, slope j := by
    simpa [v, coeff_C_mul] using coeff_prod_of_natDegree_le Finset.univ v 1 (fun j _ => linear j)
  rw [← top]
  simpa [p, v, eval_prod, Lagrange.nodalWeight, Finset.prod_inv_distrib, div_eq_mul_inv]
    using (Lagrange.coeff_eq_sum t.injective.injOn deg).symm

/-- At parameter `t`, read each coordinate or its complement relative to `t`. -/
def readAt (a : Fin m → Bool) (t : K) (x : V K m) :=
  ∏ j, if a j then x j else t - x j

/-- A matching bit gives slope one and a mismatch gives slope zero.
The initial scratch vector `x` contributes only to the offsets. -/
lemma recover (t : Fin (m + 1) ↪ K) (a b : Fin m → Bool) (x : V K m) :
    (∑ i, readAt a (t i) (t i • bits K b + x) * Lagrange.nodalWeight Finset.univ t i) =
      if a = b then 1 else 0 := by
  let slope j : K := if a j = b j then 1 else 0
  let offset j := if a j then x j else -x j
  have sample i : readAt a (t i) (t i • bits K b + x) =
      ∏ j, (slope j * t i + offset j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, bits, slope, offset]
    cases a j
    · cases b j
      · simp [sub_eq_add_neg]
      · simp [sub_add_eq_sub_sub]
    · cases b j
      · simp
      · simp
  simp only [sample, recover_prod]
  simp only [slope, Fintype.prod_boole, ← funext_iff]

variable (T : Type)

def shift (z : V K m) : Perm (V K m × T) := prodCongr (Equiv.addLeft z) (Equiv.refl _)

lemma shift_add (v w : V K m) : shift T (v+w) = shift T v * shift T w :=
  Equiv.ext fun _ => Prod.ext (add_assoc ..) rfl

lemma shift_zero : shift T (0 : V K m) = 1 :=
  Equiv.ext fun _ => Prod.ext (zero_add _) rfl

lemma shift_steps (c : A → Fin m → Bool) (s : K) :
    Steps Click m (fun a => shift T (s • bits K (c a))) := by
  let v (a : A) := s • bits K (c a)
  refine ⟨fun j a => shift T (Pi.single j (v a j)),
    fun j => ⟨shift T (Pi.single j s), fun a => ?_⟩, fun a => ?_⟩
  · cases h : c a j <;> simp [v, bits, h, shift_zero]
  · rw [word_of_add _ (shift_add T) (shift_zero T), Finset.univ_sum_single (v a)]

/-- Shift by the parameter times the address. Project the interpolation
summands to bits with a binary-linear map taking one to one. -/
lemma field_mask [Module B K] (c : A ↪ (Fin m → Bool)) (t : Fin (m + 1) ↪ K) :
    Mask A (V K m × T) m (m + 1) := by
  obtain ⟨f, f1⟩ := Module.Projective.exists_dual_eq_one B (one_ne_zero (α := K))
  let read i (s : V K m × T) (a : A) :=
    f (readAt (c a) (t i) s.1 * Lagrange.nodalWeight Finset.univ t i)
  let move i a := shift T (t i • bits K (c a))
  refine ⟨read, move, fun i => shift_steps T c _, fun a s => funext fun b => ?_⟩
  rw [Finset.sum_apply]
  have shifted i : (move i a s).1 = t i • bits K (c a) + s.1 := rfl
  simp only [read, shifted, ← map_sum, recover, c.injective.eq_iff]
  simp [single, apply_ite f, f1]

end Line

open Fintype in
public theorem mask
    {A S : Type} [Finite A] [Finite S]
    {m : ℕ} (a : Nat.card A ≤ 2 ^ m) (s : 2 ^ (m * (m + 1)) ∣ Nat.card S)
    : Mask A S m (m + 1) := by
  let := ofFinite A
  let := ofFinite S
  rw [Nat.card_eq_fintype_card] at a s
  obtain ⟨k, kS⟩ := s
  obtain ⟨c⟩ : Nonempty (A ↪ (Fin m → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using a)
  let K := GaloisField 2 (m + 1)
  let := ofFinite K
  have q : card K = 2 ^ (m + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (m + 1) (by omega)
  obtain ⟨e⟩ : Nonempty (Fin (m + 1) ↪ K) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [card_fin, q]
      exact Nat.lt_two_pow_self.le)
  apply (Line.field_mask (Fin k) c e).frame
  exact equivOfCardEq (by simp [Line.V, q, kS, pow_mul'])
