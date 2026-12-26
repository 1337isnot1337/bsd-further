module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinant gluing

When the two off-diagonal blocks of a matrix are sums of outer products
indexed by modes, one may introduce a row and column for every mode.
Expanding in the newly added rows records a subset of modes, each used at
most once. For a fixed subset the determinant separates into two factors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound

open Matrix Finset
open scoped Classical

variable {I J A B : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Rows and columns have two colors. Each column uses the data of its color,
and nonzero entries can only join like colors. A nonzero term supplies the
permutation needed to put the rows in the same order as the columns. -/
private theorem separate (M : A → B → Matrix I I ℤ) (r c : I → Bool)
    (pair : ∀ a b i j, M a b i j ≠ 0 → r i = c j)
    (left : ∀ a b b' i j, c j = true → M a b i j = M a b' i j)
    (right : ∀ a a' b i j, c j = false → M a b i j = M a' b i j) :
    ∃ f : A → ℤ, ∃ g : B → ℤ, ∀ a b, (M a b).det = f a * g b := by
  by_cases z : ∀ a b, (M a b).det = 0
  · exact ⟨fun _ => 0, fun _ => 0, fun a b => by simp [z]⟩
  push Not at z
  obtain ⟨a₀, b₀, z⟩ := z
  rw [det_apply] at z
  obtain ⟨σ, _, hs⟩ := exists_ne_zero_of_sum_ne_zero z
  have keep (i) : r (σ i) = c i :=
    pair a₀ b₀ _ _ (fun h => (right_ne_zero_of_mul hs) (prod_eq_zero (mem_univ i) h))
  let N a b := (M a b).submatrix σ id
  let p i := c i = true
  let q i := ¬ p i
  refine ⟨fun a => (N a b₀).toSquareBlockProp p |>.det,
    fun b => ↑((Equiv.Perm.sign σ)⁻¹ : ℤˣ) * ((N a₀ b).toSquareBlockProp q).det, ?_⟩
  intro a b
  have tri : ∀ i, ¬p i → ∀ j, p j → N a b i j = 0 := by
    intro i hi j hj
    by_contra hn
    exact hi ((keep i).symm.trans ((pair a b _ _ hn).trans hj))
  have l : (N a b).toSquareBlockProp p = (N a b₀).toSquareBlockProp p :=
    Matrix.ext fun i j => left _ _ _ _ _ j.property
  have k : (N a b).toSquareBlockProp q = (N a₀ b).toSquareBlockProp q :=
    Matrix.ext fun i j => right _ _ _ _ _ (Bool.eq_false_iff.mpr j.property)
  have e := (N a b).twoBlockTriangular_det p tri
  rw [l, k, show (N a b).det = _ from det_permute σ (M a b)] at e
  rw [mul_left_comm, ← e, ← mul_assoc, Int.cast_id, Units.inv_mul, one_mul]

/-- For a fixed subset, use the incoming coupling on the chosen rows,
and the identity on the others. -/
def masked {R : Type} [CommRing R] (D : Matrix I I R) (U : Matrix I J R)
    (V : Matrix J I R) (s : Finset J) : Matrix (I ⊕ J) (I ⊕ J) R :=
  Matrix.of fun i j => match i with
    | .inl a => Sum.elim (D a) (U a) j
    | .inr b => if b ∈ s then Sum.elim (fun k => -V b k) (fun _ => 0) j
        else Sum.elim (fun _ => 0) ((1 : Matrix J J R) b) j

theorem expand {R : Type} [CommRing R] (D : Matrix I I R) (U : Matrix I J R)
    (V : Matrix J I R) (t : J → R) :
    (D + U * Matrix.of (fun i j => t i * V i j)).det =
      ∑ s : Finset J, (∏ i ∈ s, t i) * (masked D U V s).det := by
  let W := Matrix.of fun i j => t i * V i j
  rw [← sub_neg_eq_add, ← Matrix.mul_neg, ← det_fromBlocks_one₂₂]
  have rowExp (M : Matrix (I ⊕ J) (I ⊕ J) R) := (det_transpose M).symm.trans (det_apply' M.transpose)
  simp only [rowExp, Fintype.prod_sum_type, transpose_apply, mul_sum]
  rw [sum_comm (s := (univ : Finset (Finset J)))]
  apply sum_congr rfl
  intro σ _
  let Y (j : J) := Sum.elim (fun i => -V j i) (fun _ : J => 0) (σ (.inr j))
  let Z (j : J) := Sum.elim (fun _ : I => 0) ((1 : Matrix J J R) j) (σ (.inr j))
  have h (j : J) : fromBlocks D U (-W) 1 (.inr j) (σ (.inr j)) = t j * Y j + Z j := by
    unfold Y Z
    cases σ (.inr j) <;> simp [W]
  unfold W at h
  simp_rw [h]
  rw [Fintype.prod_add, mul_sum, mul_sum]
  apply sum_congr rfl
  intro s _
  have top (i : I) : fromBlocks D U (-W) 1 (.inl i) (σ (.inl i)) =
      masked D U V s (.inl i) (σ (.inl i)) := by
    cases σ (.inl i) <;> simp [masked]
  unfold W at top
  have bot : (∏ i, masked D U V s (.inr i) (σ (.inr i))) =
      (∏ i ∈ s, Y i) * ∏ i ∈ sᶜ, Z i := by
    rw [← prod_mul_prod_compl s]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by simp [masked, hi, Y])
      (prod_congr rfl fun i hi => by simp [masked, mem_compl.mp hi, Z])
  simp_rw [top]
  rw [bot, prod_mul_distrib]
  ac_rfl

/-- The diagonal block, emissions and receptions at one end. -/
structure Port (I J : Type) where
  core : Matrix I I ℤ
  emit : Matrix I J ℤ
  take : Matrix J I ℤ

namespace Port

def corePair (a b : Port I J) :=
  Matrix.fromBlocks a.core (0 : Matrix I I ℤ) 0 b.core

def inputs (color : J → Bool) (a b : Port I J) : Matrix (I ⊕ I) J ℤ :=
  Matrix.of fun i j => Sum.elim (fun k => if color j then a.emit k j else 0)
    (fun k => if color j then 0 else b.emit k j) i

def outputs (color : J → Bool) (a b : Port I J) : Matrix J (I ⊕ I) ℤ :=
  Matrix.of fun j i => Sum.elim (fun k => if color j then 0 else a.take j k)
    (fun k => if color j then b.take j k else 0) i

def term (color : J → Bool) (a b : Port I J) (s : Finset J) :=
  masked (a.corePair b) (inputs color a b) (outputs color a b) s

private theorem fixed (color : J → Bool) (s : Finset J) :
    ∃ f : Port I J → ℤ, ∃ g : Port I J → ℤ,
      ∀ a b, (term color a b s).det = f a * g b := by
  let side := Sum.elim (fun _ : I => true) (fun _ : I => false)
  let r := Sum.elim side (fun j => if j ∈ s then !color j else color j)
  let c := Sum.elim side color
  refine separate (fun a b : Port I J => term color a b s) r c ?_ ?_ ?_
  · rintro a b ((i|i)|i) j
    all_goals
      rcases j with (j|j)|j
      all_goals simp [term, masked, inputs, outputs, corePair, r, c, side, one_apply] <;> grind
  · rintro a b b' ((i|i)|i) ((j|j)|j)
    all_goals simp [term, masked, inputs, outputs, corePair, c, side] <;> grind
  · rintro a a' b ((i|i)|i) ((j|j)|j)
    all_goals simp [term, masked, inputs, outputs, corePair, c, side] <;> grind

def join {R : Type} [CommRing R] (color : J → Bool) (a b : Port I J) (t : J → R) :
    Matrix (I ⊕ I) (I ⊕ I) R :=
  (a.corePair b).map Int.cast + (inputs color a b).map Int.cast *
    Matrix.of (fun i j => t i * (outputs color a b i j : ℤ))

/-- Determinant gluing formula. Every mode occurs at most once in a term.
The two coefficient functions are integral and independent of the weights. -/
theorem glue {R : Type} [CommRing R] (color : J → Bool) (t : J → R) :
    ∃ f g : Port I J → Finset J → ℤ, ∀ a b,
      (join color a b t).det = ∑ s : Finset J, (∏ i ∈ s, t i) * ↑(f a s * g b s) := by
  choose f g h using fixed (I := I) color
  refine ⟨fun a s => f s a, fun b s => g s b, fun a b => ?_⟩
  let V := outputs color a b
  rw [join]
  have e := expand ((a.corePair b).map (Int.cast : ℤ → R))
    ((inputs color a b).map Int.cast) (V.map Int.cast) t
  refine e.trans (sum_congr rfl fun s _ => ?_)
  rw [← h]
  congr 1
  change _ = (Int.castRingHom R) (term color a b s).det
  rw [RingHom.map_det]
  congr 1
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [V, term, masked, one_apply]

end Port
end OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Compound
